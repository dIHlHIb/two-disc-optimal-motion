#!/bin/sh
# Checks the Lean part.
set -eu
export CC=cc
export LC_ALL=C
cd "$(dirname "$0")"
runlean() {
  lean -j1 -DElab.async=false "$@"
}
version=$(runlean --version)
case "$version" in
  "Lean (version 4.19.0,"*) ;;
  *) echo "$version" >&2; exit 1 ;;
esac
bad='(^|[^[:alnum:]_])(sorry|admit|axiom|axioms|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool|ofReduceNat|notation|macro|macro_rules|syntax|elab|run_tac|run_cmd|extern)([^[:alnum:]_]|$)'
if grep -En "$bad" lean/*.lean; then exit 1; else test "$?" = 1; fi
build=$(mktemp -d .lean-check.XXXXXX)
cleanup() {
  rm -f "$build"/*.lean "$build"/*.olean "$build"/*.log
  rmdir "$build"
}
trap cleanup 0
trap 'exit 1' HUP INT TERM
cp lean/*.lean "$build"/
(
  cd "$build"
  export LEAN_PATH=.
  for unit in Chain Inverse Transfer Costs Vertices Dual Flow Square Main; do
    echo "Checking $unit"
    runlean -DwarningAsError=true -o "$unit.olean" "$unit.lean"
  done
  set -- Motion.inverse Motion.straighten Motion.columns Motion.transfer Motion.tent_system Motion.tent_lift Motion.taxi_law Motion.pointwise Motion.velocity_example Motion.lens Motion.lens_example Motion.balance Motion.budget Motion.optimal_cut Motion.optimal_splice Motion.attainment Motion.flow_example Motion.Square.missing Motion.gauge_example Motion.costBound Motion.simultaneous Motion.differences Motion.ray_system Motion.polygonal Motion.ray_example Motion.Swap.cuts_disc
  echo 'import Main' > Audit.lean
  for claim do echo "#print axioms $claim" >> Audit.lean; done
  runlean Audit.lean > audit.log
  cat audit.log
  awk -v count="$#" '
    /does not depend on any axioms$/ {n++; next}
    /depends on axioms: \[/ {
      n++
      sub(/^.*depends on axioms: \[/,"")
      if (!sub(/\]$/,"")) exit 1
      m=split($0,parts,/, */)
      for(i=1;i<=m;i++)
        if(parts[i]!="propext" && parts[i]!="Quot.sound" && parts[i]!="Classical.choice") exit 1
      next
    }
    {exit 1}
    END {if(n!=count) exit 1}
  ' audit.log
  reject() {
    sed "$1" Main.lean > Broken.lean
    if cmp -s Main.lean Broken.lean; then echo "Missing mutation $1"; exit 1; fi
    if runlean Broken.lean > broken.log 2>&1; then echo "Accepted mutation $1"; exit 1; fi
    grep -Eq 'Broken.lean:[0-9]+:[0-9]+: error:' broken.log || { cat broken.log; exit 1; }
    if grep -Ei 'timeout|heartbeat|memory|stack overflow|unknown module' broken.log; then exit 1; fi
    echo "Rejected $1"
  }
  reject 's/System 2 1 2/System 2 1 3/'
  reject 's/Frame 0 3 4 5/Frame 0 3 4 4/'
  reject 's/flow twoCuts false = 4/flow twoCuts false = 3/'
)

