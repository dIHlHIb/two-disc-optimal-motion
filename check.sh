#!/bin/sh
set -eu
exec python3 -B - "$0" <<'PY'
"""Build the local Lean modules and compare the complete axiom transcript."""
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile

root = Path(sys.argv[1]).resolve().parent
src = root / "lean"
pin = root / "lean-toolchain"
toolchain = pin.read_text(encoding="utf-8").strip()
if toolchain != "leanprover/lean4:v4.19.0":
    sys.exit("Expected the Lean 4.19.0 toolchain pin")
exe = shutil.which(os.environ.get("LEAN") or "lean")
if not exe:
    sys.exit("Install Lean 4.19.0 on PATH or set LEAN to its executable")
# Keep the name of the elan proxy, even if it is a symbolic link.
lean = os.path.abspath(exe)
env = dict(os.environ, ELAN_TOOLCHAIN=toolchain, LEAN_PATH=".", LEAN_NUM_THREADS="1")
allowed = {"propext", "Classical.choice", "Quot.sound"}
forbidden = re.compile(
    r"\b(sorry|sorryAx|admit|axioms?|unsafe|implemented_by|extern|opaque|"
    r"native_decide|ofReduceBool|ofReduceNat|run_tac|run_cmd|elab|elab_rules|"
    r"syntax|notation|macro_rules|infix[lr]?|prefix|postfix)\b")
request = re.compile(r"^#print axioms ([\w.]+)$", re.M)
report = re.compile(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])")


def run(*args):
    return subprocess.run([lean, "-j1", "-DwarningAsError=true"] + list(args),
                          cwd=str(work), env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def check_module(path):
    source = (work / path).read_text(encoding="utf-8")
    hit = forbidden.search(request.sub("", source))
    if hit:
        sys.exit("Disallowed source in {}: {}".format(path, hit.group()))
    print("Checking", path, flush=True)
    result = run("-o", str(path.with_suffix(".olean")), str(path))
    output = result.stdout.decode("utf-8")
    print(output, end="", flush=True)
    names = request.findall(source)
    lines = output.splitlines()
    if result.returncode or len(names) != len(lines):
        sys.exit("Build failed or unexpected output in " + str(path))
    for name, line in zip(names, lines):
        match = report.fullmatch(line)
        if not match or not ("." + match.group(1)).endswith("." + name):
            sys.exit("Unexpected report: " + line)
        if match.group(2) and set(match.group(2).split(", ")) - allowed:
            sys.exit("Unexpected axiom: " + line)
    transcript.extend(result.stdout)


def build(name):
    if name in done:
        return
    if name in visiting:
        sys.exit("Import cycle at " + name)
    visiting.add(name)
    path = modules[name]
    source = (work / path).read_text(encoding="utf-8")
    for dep in re.findall(r"^import\s+([\w.]+)", source, re.M):
        if dep in modules:
            build(dep)
    check_module(path)
    visiting.remove(name)
    done.add(name)


def reject(module, target, before, after):
    # Change just the chosen theorem statement in a disposable copy.
    source = (work / (module + ".lean")).read_text(encoding="utf-8")
    start = source.index("theorem " + target + " ")
    end = source.index(":= by", start)
    statement = source[start:end]
    if statement.count(before) != 1:
        sys.exit("Missing negative test for " + target)
    changed = source[:start] + statement.replace(before, after) + source[end:]
    (work / "Mutant.lean").write_text(changed, encoding="utf-8")
    result = run("Mutant.lean")
    log = result.stdout.decode("utf-8")
    if (result.returncode != 1 or
            not re.search(r"Mutant\.lean:\d+:\d+: error: (type mismatch|tactic |unsolved goals|"
                          r"omega |application type mismatch|expected type|decide )", log) or
            re.search(r"timeout|heartbeat|memory|stack overflow|unknown module", log, re.I)):
        sys.exit("Expected a proof failure for " + target + "\n" + log)
    print("Rejected change to", target, flush=True)


def stop(signum, frame):
    sys.exit(128 + signum)


signal.signal(signal.SIGTERM, stop)
if hasattr(signal, "SIGHUP"):
    signal.signal(signal.SIGHUP, stop)

with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    shutil.copyfile(str(pin), str(work / pin.name))
    version = run("--version")
    print(version.stdout.decode("utf-8").strip(), flush=True)
    if version.returncode or not version.stdout.startswith(b"Lean (version 4.19.0,"):
        sys.exit("Use Lean 4.19.0")

    modules = {}
    for file in sorted(src.rglob("*.lean")):
        path = file.relative_to(src)
        name = ".".join(path.with_suffix("").parts)
        if name in modules:
            sys.exit("Duplicate module " + name)
        modules[name] = path
        (work / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(str(file), str(work / path))

    done, visiting, transcript = set(), set(), bytearray()
    for name in sorted(modules):
        build(name)

    # Keep the list of requested reports independent of the expected output.
    claims = """
inverse straighten columns transfer tent_system tent_lift taxi_law pointwise
velocity_example lens lens_example balance budget optimal_cut optimal_splice
attainment flow_example Square.missing gauge_example costBound simultaneous
differences ray_system polygonal ray_example Swap.cuts_disc outward
coefficients polygonTurn links polygonMatrix groupBound reduction clearChord
geometryExample reductionExample clearExample passage hit crossRay ordered
partitionCost telescope grouped followsSide polyline routeDiamond detourExample
slope refined chooseMesh splitMesh scaleRoute meshExterior meshAcross
repeatCost unmesh finiteReduction unsplit finiteExample exactPointwise
irrationalExample makespanBound Stationarity.run optimum stationaryExample
lengthsBound tightDirection minMax equalExample restrict remaining concatenate
flowThreshold flowPaths flowPathExample
""".split()
    audit = Path("Audit.lean")
    commands = ["import " + m for m in
                "Main Example Diamond Unsplit Optimum MinMax ClockExample".split()]
    commands.extend("#print axioms Motion." + claim for claim in claims)
    (work / audit).write_text("\n".join(commands) + "\n", encoding="utf-8")
    check_module(audit)

    if not transcript or transcript != (src / "AXIOMS.txt").read_bytes():
        sys.exit("Axiom reports differ from lean/AXIOMS.txt")
    reject("Main", "tent_system", "System 2 1 2", "System 2 1 3")
    reject("Main", "velocity_example", "Frame 0 3 4 5", "Frame 0 3 4 4")
    reject("Main", "flow_example", "flow twoCuts false = 4", "flow twoCuts false = 3")
    print("Passed: {} modules, {} axiom reports.".format(len(done), transcript.count(b"\n")))
PY
