"""Independent check: optimise discretised motions directly in the four-dimensional configuration space.

Nothing is imported from formula.py and no structural result is used. Unknowns are waypoints of both
robots; between waypoints both move linearly and simultaneously. An augmented Lagrangian with an L-BFGS
inner loop keeps every relative step outside K. The returned cost is evaluated without smoothing and the
motion is re-checked for collisions, so every returned value is an upper bound for the true optimum.
"""
from math import atan2, cos, hypot, pi, sin, sqrt
import random


def separation(p, q, K):
    """Signed gap of segment pq from K and its gradient with respect to p and q."""
    dx, dy = q[0] - p[0], q[1] - p[1]
    if K == 'disc':
        n = dx * dx + dy * dy
        t = 0.0 if n < 1e-30 else min(1.0, max(0.0, -(p[0] * dx + p[1] * dy) / n))
        x, y = p[0] + t * dx, p[1] + t * dy
        d = max(hypot(x, y), 1e-12)
        return d - 2, ((1 - t) * x / d, (1 - t) * y / d), (t * x / d, t * y / d)
    # Separating axis: best edge normal of K, or the normal of the segment itself.
    best = None
    for (x, y), (u, v) in zip(K, K[1:] + K[:1]):
        d = hypot(u - x, v - y)
        nx, ny = (v - y) / d, (x - u) / d
        h = nx * x + ny * y
        f, g = nx * p[0] + ny * p[1] - h, nx * q[0] + ny * q[1] - h
        s = min(f, g)
        if best is None or s > best[0]:
            best = (s, (nx, ny), (0.0, 0.0)) if f < g else (s, (0.0, 0.0), (nx, ny))
    d = hypot(dx, dy)
    if d > 1e-9:
        for sg in (1, -1):
            nx, ny = -sg * dy / d, sg * dx / d
            X = max(K, key=lambda z: nx * z[0] + ny * z[1])
            s = nx * (p[0] - X[0]) + ny * (p[1] - X[1])
            if s > best[0]:
                # Derivative of the distance from X to the line pq.
                t = ((X[0] - p[0]) * dx + (X[1] - p[1]) * dy) / d / d
                best = (s, ((1 - t) * nx, (1 - t) * ny), (t * nx, t * ny))
    return best


def lbfgs(f, x, steps, memory=12):
    v, g = f(x)
    S = []
    n = range(len(x))
    for _ in range(steps):
        q = g[:]
        al = []
        for s, y, r in reversed(S):
            a = r * sum(map(float.__mul__, s, q))
            al.append(a)
            q = [u - a * w for u, w in zip(q, y)]
        if S:
            s, y, r = S[-1]
            c = 1 / r / sum(w * w for w in y)
        else:
            c = .1 / (1e-12 + sqrt(sum(w * w for w in g)))
        q = [c * u for u in q]
        for (s, y, r), a in zip(S, reversed(al)):
            b = r * sum(map(float.__mul__, y, q))
            q = [u + (a - b) * w for u, w in zip(q, s)]
        slope = -sum(map(float.__mul__, g, q))
        if slope > -1e-14:
            break
        t = 1.0
        for _ in range(30):
            z = [x[i] - t * q[i] for i in n]
            nv, ng = f(z)
            if nv <= v + 1e-4 * t * slope:
                break
            t *= .4
        else:
            if not S:
                break
            S = []
            continue
        s, y = [z[i] - x[i] for i in n], [ng[i] - g[i] for i in n]
        sy = sum(map(float.__mul__, s, y))
        if sy > 1e-16:
            S.append((s, y, 1 / sy))
            S = S[-memory:]
        done = v - nv < 1e-10
        x, v, g = z, nv, ng
        if done:
            break
    return x


def smooth_max(a, b, mu):
    s = sqrt((a - b) ** 2 + mu * mu)
    w = (a - b) / s
    return (a + b + s) / 2, (1 + w) / 2, (1 - w) / 2


def cost(kind, P, N1, K):
    """Unsmoothed cost and smallest gap of a piecewise linear motion."""
    LA = LB = joint = tail = 0.0
    worst = 1e9
    for k, ((a, b), (c, d)) in enumerate(zip(P, P[1:])):
        worst = min(worst, separation((a[0] - b[0], a[1] - b[1]), (c[0] - d[0], c[1] - d[1]), K)[0])
        A, B = hypot(c[0] - a[0], c[1] - a[1]), hypot(d[0] - b[0], d[1] - b[1])
        LA += A
        LB += B
        if k < N1:
            joint += max(A, B)
        else:
            tail += B
    return (max(LA, LB) if kind == 'minmax' else 2 * joint + tail if kind == 'flowA' else joint), worst


def solve(kind, P, N1, K, margin, schedule):
    """Local optimisation of the interior waypoints of P (A rests from waypoint N1 on)."""
    N = len(P) - 1
    first, last = P[0], P[-1]
    flow = kind == 'flowA'

    def unpack(x):
        return [first] + [((x[i], x[i + 1]) if i // 4 + 1 < N1 else last[0], (x[i + 2], x[i + 3]))
                          for i in range(0, len(x), 4)] + [last]
    lam = [0.0] * N

    def objective(x, mu, rho):
        P = unpack(x)
        G = [[0.0] * 4 for _ in P]
        total = LA = LB = 0.0
        store = []
        for k in range(N):
            (a, b), (c, d) = P[k], P[k + 1]
            ux, uy, vx, vy = c[0] - a[0], c[1] - a[1], d[0] - b[0], d[1] - b[1]
            A, B = sqrt(ux * ux + uy * uy + mu * mu), sqrt(vx * vx + vy * vy + mu * mu)
            if kind == 'minmax':
                LA += A
                LB += B
                wa = wb = 1.0
            elif k < N1:
                s, wa, wb = smooth_max(A, B, mu)
                f = 2 if flow else 1
                total += f * s
                wa *= f
                wb *= f
            else:
                total += B
                wa, wb = 0.0, 1.0
            store.append((wa * ux / A, wa * uy / A, wb * vx / B, wb * vy / B))
        fa = fb = 1.0
        if kind == 'minmax':
            total, fa, fb = smooth_max(LA, LB, mu)
        for k, (p, q, r, s) in enumerate(store):
            for i, v in enumerate((p * fa, q * fa, r * fb, s * fb)):
                G[k][i] -= v
                G[k + 1][i] += v
        for k in range(N):
            (a, b), (c, d) = P[k], P[k + 1]
            s, g, h = separation((a[0] - b[0], a[1] - b[1]), (c[0] - d[0], c[1] - d[1]), K)
            z = lam[k] + rho * (margin - s)
            if z > 0:
                total += z * z / 2 / rho
                for M, w in ((G[k], g), (G[k + 1], h)):
                    M[0] -= z * w[0]
                    M[1] -= z * w[1]
                    M[2] += z * w[0]
                    M[3] += z * w[1]
        g = []
        for k in range(1, N):
            g += G[k] if k < N1 else [0.0, 0.0] + G[k][2:]
        return total, g

    x = [float(v) for a, b in P[1:-1] for v in a + b]
    for mu, rho, it in schedule:
        x = lbfgs(lambda z: objective(z, mu, rho), x, it)
        P = unpack(x)
        for k in range(N):
            (a, b), (c, d) = P[k], P[k + 1]
            s = separation((a[0] - b[0], a[1] - b[1]), (c[0] - d[0], c[1] - d[1]), K)[0]
            lam[k] = max(0.0, lam[k] + rho * (margin - s))
    return P


COARSE = ((.3, 3, 60), (.1, 10, 80), (.03, 30, 100), (.01, 100, 120), (.003, 100, 150), (.001, 300, 150),
          (.0003, 300, 200), (.0001, 1000, 200))
FINE = ((.003, 100, 100), (.001, 300, 150), (.0003, 300, 200), (.0001, 1000, 200), (.0001, 1000, 200))


def optimise(kind, a0, b0, a1, b1, K='disc', side=1, N=9, seed=0, levels=2):
    """kind: makespan, minmax, flowA (A arrives first) or flowB (B first); side: initial homotopy guess.
    Returns the costs after each refinement level (upper bounds, 1e9 if no collision-free motion was
    produced at that level) and the last motion. Every step has to keep a positive margin during the search,
    so start or goal positions in contact with K usually give 1e9."""
    if kind == 'flowB':
        neg = K if K == 'disc' else [(-x, -y) for x, y in K]
        v, path = optimise('flowA', b0, a0, b1, a1, neg, side, N, seed, levels)
        return v, [(b, a) for a, b in path]
    rnd = random.Random(seed)
    N1 = N * 2 // 3 if kind == 'flowA' else N
    r0, r1 = (a0[0] - b0[0], a0[1] - b0[1]), (a1[0] - b1[0], a1[1] - b1[1])
    t0 = atan2(r0[1], r0[0])
    turn = (side * (atan2(r1[1], r1[0]) - t0)) % (2 * pi)
    size = 2.2 if K == 'disc' else 1.1 * max(hypot(*z) for z in K)
    P = [(a0, b0)]
    for k in range(1, N):
        f = k / N
        rad = max(size, (1 - f) * hypot(*r0) + f * hypot(*r1)) * (1 + .15 * rnd.random())
        g = t0 + side * turn * f
        r = (rad * cos(g), rad * sin(g))
        m = [((1 - f) * (a0[i] + b0[i]) + f * (a1[i] + b1[i])) / 2 + rnd.gauss(0, .15) for i in (0, 1)]
        a = (m[0] + r[0] / 2, m[1] + r[1] / 2) if k < N1 else a1
        P.append((a, (a[0] - r[0], a[1] - r[1])))
    P.append((a1, b1))
    out = []
    for level in range(levels + 1):
        for margin in (1e-5, 1e-4, 1e-3):
            Q = solve(kind, P, N1, K, margin, FINE if level else COARSE)
            v, worst = cost(kind, Q, N1, K)
            if worst >= 0:
                break
        else:
            v = 1e9
        out.append(v)
        if level == levels:
            return out, Q
        P, M = [Q[0]], N1                       # halve every step that touches K
        for k, ((a, b), (c, d)) in enumerate(zip(Q, Q[1:])):
            s = separation((a[0] - b[0], a[1] - b[1]), (c[0] - d[0], c[1] - d[1]), K)[0]
            if s < 3e-3:
                P.append((((a[0] + c[0]) / 2, (a[1] + c[1]) / 2), ((b[0] + d[0]) / 2, (b[1] + d[1]) / 2)))
                M += k < N1
            P.append((c, d))
        N1 = M
