"""Regenerates data/instances.json (deterministic): 16 disc instances and 4 convex-polygon instances."""
import json
import os
import random
from math import cos, hypot, pi, sin
from formula import chord_clear, optimum

rnd = random.Random(2026)
out = [dict(name='crossing', K='disc', a0=[0, 0], b0=[4, 0], a1=[4, 3], b1=[0, 3]),
       dict(name='near swap', K='disc', a0=[-1.01, 0], b0=[1.01, 0], a1=[1.01, 0], b1=[-1.01, 0])]
POLY = [('triangle', [(-1.5, -1.0), (1.7, -0.6), (0.2, 1.9)]),
        ('quadrilateral', [(-1.8, -0.4), (0.3, -1.6), (1.4, 0.2), (-0.2, 1.1)]),
        ('square', [(-1, -1), (1, -1), (1, 1), (-1, 1)]),
        ('pentagon', [(-1.0, -1.2), (1.1, -1.3), (1.8, 0.1), (0.3, 1.5), (-1.4, 0.6)])]


def draw(K):
    """Random placements; the robots tend to exchange sides."""
    while True:
        q = [round(rnd.uniform(-1, 1), 2) for _ in range(2)]
        g = rnd.uniform(0, 2 * pi)
        h = g + pi + rnd.uniform(-.9, .9)
        r, s = rnd.uniform(1.02, 1.9), rnd.uniform(1.02, 1.9)
        a0, b0 = [round(r * v, 2) for v in (cos(g), sin(g))], [round(-r * v, 2) for v in (cos(g), sin(g))]
        a1 = [round(q[i] + s * v, 2) for i, v in enumerate((cos(h), sin(h)))]
        b1 = [round(q[i] - s * v, 2) for i, v in enumerate((cos(h), sin(h)))]
        r0, r1 = [u - v for u, v in zip(a0, b0)], [u - v for u, v in zip(a1, b1)]
        if min(hypot(*r0), hypot(*r1)) < 2.02 or chord_clear(r0, r1, K):
            continue
        d = max(hypot(*[u - v for u, v in zip(x, y)]) for x, y in ((a0, a1), (b0, b1)))
        if optimum('makespan', a0, b0, a1, b1, K) > d + .02:       # keep instances where avoidance costs time
            return dict(a0=a0, b0=b0, a1=a1, b1=b1)


for k in range(12):
    out.append(dict(name='random %d' % (k + 1), K='disc', **draw('disc')))
out.append(dict(name='one straight', K='disc', a0=[-3, 0], b0=[1.5, 1], a1=[3, 0.5], b1=[-1, 0]))
out.append(dict(name='clear chord', K='disc', a0=[-3, 0], b0=[0, 3], a1=[1, 1], b1=[2, 4]))
for name, K in POLY:
    out.append(dict(name=name, K=K, **draw(K)))
here = os.path.dirname(os.path.abspath(__file__))
json.dump(out, open(os.path.join(here, '..', 'data', 'instances.json'), 'w'), indent=1)
print(len(out), 'instances')
