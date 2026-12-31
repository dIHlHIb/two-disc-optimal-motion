"""Reproduce the numerical checks. Default: about one to three minutes, one core, standard library only.

  python3 run_all.py            quick run (one refinement level)
  python3 run_all.py --full     two refinement levels, the setting of the table in the paper
  python3 run_all.py --full --only 0:5 --out part.json    a slice of the instances
"""
import argparse
import json
import os
import random
import sys
import time
from fractions import Fraction as F
from math import hypot

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'src'))
from direct import optimise, separation                                             # noqa: E402
from formula import flowtime, makespan_motion, optimum                  # noqa: E402


def check_matrix(count=200):
    """Straightening lemma in exact rational arithmetic on random convex chains."""
    rnd = random.Random(5)
    done = 0
    while done < count:
        m = rnd.randint(2, 7)
        v = sorted({(F(rnd.randint(-19, 19)), -F(rnd.randint(1, 40))) for _ in range(m)})
        v = [(F(-20), F(0))] + v + [(F(20), F(0))]
        hull = []
        for p in v:
            while len(hull) > 1 and ((hull[-1][0] - hull[-2][0]) * (p[1] - hull[-2][1])
                                     - (hull[-1][1] - hull[-2][1]) * (p[0] - hull[-2][0])) <= 0:
                hull.pop()
            hull.append(p)
        v, m = hull, len(hull) - 1
        if m < 2:
            continue
        o = (F(rnd.randint(-19, 19)), F(0))
        x = [v[0]]
        for p in v[1:-1]:
            t = F(rnd.choice((0, rnd.randint(1, 50))), 7)
            x.append((p[0] + t * (p[0] - o[0]), p[1] + t * (p[1] - o[1])))
        x.append(v[-1])
        e = [(q[0] - p[0], q[1] - p[1]) for p, q in zip(v, v[1:])]
        d = [(q[0] - p[0], q[1] - p[1]) for p, q in zip(x, x[1:])]
        M = [[F(i == j) for j in range(m)] for i in range(m)]
        for i in range(1, m):                       # x_i - v_i = alpha e_i - beta e_(i+1)
            (a, b), (c, f) = e[i - 1], e[i]
            w = (x[i][0] - v[i][0], x[i][1] - v[i][1])
            D = a * f - b * c
            al, be = (w[0] * f - w[1] * c) / D, (b * w[0] - a * w[1]) / D
            assert al >= 0 and be >= 0
            M[i - 1][i - 1] += al
            M[i - 1][i] -= be
            M[i][i - 1] -= al
            M[i][i] += be
        A = [r + [F(i == j) for j in range(m)] for i, r in enumerate(M)]
        for i in range(m):
            q = A[i][i]
            A[i] = [z / q for z in A[i]]
            for j in range(m):
                if j != i:
                    q = A[j][i]
                    A[j] = [u - q * w for u, w in zip(A[j], A[i])]
        Q = [r[m:] for r in A]
        assert all(z >= 0 for r in Q for z in r) and all(sum(c) == 1 for c in zip(*Q))
        assert all(sum(Q[i][j] * d[j][c] for j in range(m)) == e[i][c] for i in range(m) for c in (0, 1))
        done += 1
    print('straightening lemma: exact on %d random convex chains' % count, flush=True)


def explicit(I, K):
    """Check the explicit makespan motion: end point, speeds, and gap from K also between the samples.

    The speeds are difference quotients in the middle of each piece longer than 0.001. The gap is the
    smallest signed distance of a - b from K at nine times in each piece."""
    path = makespan_motion(I[0], I[1], I[2], I[3], K)
    if path is None:
        return None
    t, a, b = path[-1]
    err = max(hypot(a[0] - I[2][0], a[1] - I[2][1]), hypot(b[0] - I[3][0], b[1] - I[3][1]))
    speed, gap = 0.0, 1e9
    for (s, _, _), (u, _, _) in zip(path, path[1:]):
        for k in range(9):
            a, b = path.at(s + (u - s) * k / 8)
            r = (a[0] - b[0], a[1] - b[1])
            gap = min(gap, separation(r, r, K)[0])
        if u - s > 1e-3:
            e = min(2e-3, (u - s) / 8)
            q = [path.at((s + u) / 2 + j * e) for j in (-2, -1, 1, 2)]
            for i in (0, 1):
                v = [(q[0][i][c] - 8 * q[1][i][c] + 8 * q[2][i][c] - q[3][i][c]) / 12 / e for c in (0, 1)]
                speed = max(speed, abs(hypot(*v) - 1))
    return dict(time=t, endpoint_error=err, speed_error=speed, gap=gap)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--full', action='store_true')
    ap.add_argument('--only', default='')
    ap.add_argument('--out', default=os.path.join(HERE, 'data', 'last_run.json'))
    arg = ap.parse_args()
    data = json.load(open(os.path.join(HERE, 'data', 'instances.json')))
    if arg.only:
        i, j = map(int, arg.only.split(':'))
        data = data[i:j]
    check_matrix()
    rows, start, bad = [], time.time(), 0
    print('%-14s %-9s %10s %10s %10s' % ('instance', 'measure', 'formula', 'direct', 'excess'), flush=True)
    for z in data:
        I = [tuple(z[k]) for k in ('a0', 'b0', 'a1', 'b1')]
        K = z['K'] if z['K'] == 'disc' else [tuple(v) for v in z['K']]
        row = dict(name=z['name'], minsum=optimum('minsum', *I, K=K),
                   straight=max(hypot(I[2][0] - I[0][0], I[2][1] - I[0][1]),
                                hypot(I[3][0] - I[1][0], I[3][1] - I[1][1])))
        for kind in ('minmax', 'makespan', 'flowtime'):
            f = flowtime(*I, K=K) if kind == 'flowtime' else optimum(kind, *I, K=K)
            if kind == 'flowtime':
                # The meeting point can be rational. JSON records a display approximation.
                row['first'], row['y'], f = f[1], list(map(float, f[2])), f[0]
            runs = []
            for k in (('flowA', 'flowB') if kind == 'flowtime' else (kind,)):
                for side in (1, -1):
                    runs.append(optimise(k, *I, K=K, side=side, seed=1, levels=2 if arg.full else 1)[0])
            best = min(runs, key=lambda r: r[-1])
            row[kind] = dict(formula=f, direct=best)
            flag = '' if best[-1] >= f - 1e-6 else '   BELOW THE FORMULA'
            bad += bool(flag)
            print('%-14s %-9s %10.5f %10.5f %10.1e%s' % (z['name'], kind, f, best[-1], best[-1] - f, flag), flush=True)
        row['explicit'] = explicit(I, K)
        rows.append(row)
    json.dump(rows, open(arg.out, 'w'), indent=1)
    ex = [r['explicit'] for r in rows if r['explicit']]
    if ex:
        print('explicit makespan motions: %d, largest end point error %.1e, largest speed error %.1e, '
              'smallest gap from K %.1e' % (len(ex), max(e['endpoint_error'] for e in ex),
                                            max(e['speed_error'] for e in ex), min(e['gap'] for e in ex)))
    gaps = [(r[k]['direct'][-1] / r[k]['formula'] - 1) for r in rows for k in ('minmax', 'makespan', 'flowtime')]
    print('largest relative excess of the direct search: %.2e; values below the formula: %d; %.0f s'
          % (max(gaps), bad, time.time() - start))
    sys.exit(bad > 0)


if __name__ == '__main__':
    main()
