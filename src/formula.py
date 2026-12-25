"""Exact formulas for optimal motions of two translating convex robots (standard library only).

Relative position r = a - b must stay outside the interior of a convex body K:
the disc of radius 2 for two unit discs, or a convex polygon (counterclockwise vertices).
A chain is a list of (nx, ny, weight): unit tangent directions with arclength weights.
"""
from math import acos, atan2, cos, hypot, pi, sin, sqrt

GL4 = [(-0.8611363115940526, 0.3478548451374538), (-0.3399810435848563, 0.6521451548625461),
       (0.3399810435848563, 0.6521451548625461), (0.8611363115940526, 0.3478548451374538)]


def segment(p, q):
    x, y = q[0] - p[0], q[1] - p[1]
    d = hypot(x, y)
    return [(x / d, y / d, d)] if d > 1e-15 else []


def chord_clear(r0, r1, K):
    """True if the segment [r0, r1] avoids the interior of K."""
    dx, dy = r1[0] - r0[0], r1[1] - r0[1]
    if K == 'disc':
        n = dx * dx + dy * dy
        t = 0 if n == 0 else min(1, max(0, -(r0[0] * dx + r0[1] * dy) / n))
        return hypot(r0[0] + t * dx, r0[1] + t * dy) >= 2 - 1e-12
    lo, hi = 0.0, 1.0
    for (x, y), (u, v) in zip(K, K[1:] + K[:1]):
        c = (u - x) * (r0[1] - y) - (v - y) * (r0[0] - x)
        d = (u - x) * dy - (v - y) * dx
        if abs(d) < 1e-15:
            if c <= 1e-12:
                return True
        elif d > 0:
            lo = max(lo, -c / d)
        else:
            hi = min(hi, -c / d)
    return hi - lo <= 1e-12


def disc_arc(r0, r1, side):
    """Route around the disc of radius 2: polar angle at which its arc begins, and the angle it turns.
    side is 1 for counterclockwise and -1 for clockwise."""
    t0, t1 = atan2(r0[1], r0[0]), atan2(r1[1], r1[0])
    s0, s1 = (acos(min(1, 2 / hypot(*r))) for r in (r0, r1))
    return t0 + side * s0, (side * (t1 - t0)) % (2 * pi) - s0 - s1


def keep_vertex(hull, q):
    """Insert q into the edge of the closed polygon hull that contains it, unless q is a vertex already."""
    if q in hull:
        return hull
    best = None
    for i, (a, b) in enumerate(zip(hull, hull[1:] + hull[:1])):
        x, y = b[0] - a[0], b[1] - a[1]
        t = min(1, max(0, ((q[0] - a[0]) * x + (q[1] - a[1]) * y) / (x * x + y * y)))
        d = hypot(a[0] + t * x - q[0], a[1] + t * y - q[1])
        if best is None or d < best[0]:
            best = d, i + 1
    if best[0] > 1e-9:
        raise ValueError('relative position %r is inside K' % (q,))
    return hull[:best[1]] + [q] + hull[best[1]:]


def chains(r0, r1, K='disc', panels=6):
    """The straight chain if the chord is clear, else the two boundary chains of conv(K, r0, r1)."""
    if chord_clear(r0, r1, K):
        return [segment(r0, r1)]
    if K == 'disc':
        out = []
        for side in (1, -1):
            begin, turn = disc_arc(r0, r1, side)
            on = lambda x: (2 * cos(begin + side * x), 2 * sin(begin + side * x))
            c = segment(r0, on(0))
            h = turn / panels / 2
            for k in range(panels):
                for x, w in GL4:
                    g = begin + side * h * (2 * k + 1 + x)
                    c.append((-side * sin(g), side * cos(g), 2 * h * w))
            out.append(c + segment(on(turn), r1))
        return out
    pts = sorted(set([tuple(r0), tuple(r1)] + [tuple(v) for v in K]))
    cross = lambda o, a, b: (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    hull = []
    for run in (pts, pts[::-1]):
        part = []
        for p in run:
            while len(part) > 1 and cross(part[-2], part[-1], p) <= 1e-13:
                part.pop()
            part.append(p)
        hull += part[:-1]
    for q in (tuple(r0), tuple(r1)):        # the hull drops an endpoint that lies inside an edge
        hull = keep_vertex(hull, q)
    i = hull.index(tuple(r0))
    hull = hull[i:] + hull[:i]
    j = hull.index(tuple(r1))
    routes = [hull[:j + 1], [hull[0]] + hull[:j - 1:-1]]
    return [[e for p, q in zip(c, c[1:]) for e in segment(p, q)] for c in routes]


def length(chain):
    return sum(w for _, _, w in chain)


def lens(p, ra, rb, nx, ny):
    """Support value of {|w| <= ra, |p - w| <= rb} in direction n, with the optimal split n = a' - b'."""
    px, py = p
    if hypot(px - ra * nx, py - ra * ny) <= rb + 1e-14:
        return ra, (nx, ny), (0.0, 0.0)
    if hypot(px + rb * nx, py + rb * ny) <= ra + 1e-14:
        return px * nx + py * ny + rb, (0.0, 0.0), (-nx, -ny)
    d = hypot(px, py)
    ux, uy = px / d, py / d
    x = (d * d + ra * ra - rb * rb) / (2 * d)
    y = sqrt(max(0.0, ra * ra - x * x))
    if nx * -uy + ny * ux < 0:
        y = -y
    wx, wy = x * ux - y * uy, x * uy + y * ux
    ax, ay, bx, by = wx / ra, wy / ra, (px - wx) / rb, (py - wy) / rb
    c = ax * by - ay * bx
    if abs(c) < 1e-14:
        return wx * nx + wy * ny, (nx, ny), (0.0, 0.0)
    m1, m2 = (nx * by - ny * bx) / c, (nx * ay - ny * ax) / c
    return wx * nx + wy * ny, (m1 * ax, m1 * ay), (m2 * bx, m2 * by)


def ellipsoid(oracle, centre, radius, tol):
    """Maximise a concave function. oracle(x) -> (value or None, supergradient).
    Returns best point, best value and an upper bound for the maximum (up to rounding)."""
    n = len(centre)
    x = list(centre)
    P = [[radius ** 2 * (i == j) for j in range(n)] for i in range(n)]
    best, arg, upper = -1e300, x, 1e300
    for _ in range(3000):
        v, g = oracle(x)
        Pg = [sum(r * s for r, s in zip(row, g)) for row in P]
        s = sqrt(max(0.0, sum(a * b for a, b in zip(g, Pg))))
        if v is not None:
            if v > best:
                best, arg = v, x
            upper = min(upper, v + s)
            if upper - best < tol:
                break
        if s < 1e-300:
            break
        x = [a + b / s / (n + 1) for a, b in zip(x, Pg)]
        f = n * n / (n * n - 1.0)
        P = [[f * (P[i][j] - 2.0 / (n + 1) * Pg[i] * Pg[j] / s / s) for j in range(n)] for i in range(n)]
    return arg, best, upper


def makespan_chain(chain, dA, dB, tol=1e-9):
    """max_{|p|<=1} p.C + (1/2) int sqrt(1 - (p.nu)^2) ds; returns (value, p)."""
    cx, cy = (dA[0] + dB[0]) / 2, (dA[1] + dB[1]) / 2

    def oracle(p):
        x, y = p
        if x * x + y * y >= 1:
            return None, (-x, -y)
        v, gx, gy = x * cx + y * cy, cx, cy
        for nx, ny, w in chain:
            t = y * nx - x * ny
            s = sqrt(1 - t * t)
            v += w * s / 2
            k = w * t / s / 2
            gx += k * ny
            gy -= k * nx
        return v, (gx, gy)
    p, v, _ = ellipsoid(oracle, (0.0, 0.0), 1.0, tol)
    return v, p


def lengths_chain(chain, dA, dB, kind, tol=1e-9):
    """MinMax (dual variables p, theta) or MinSum (dual variable p); returns (value, dual point)."""
    minmax = kind == 'minmax'

    def oracle(z):
        x, y = z[:2]
        th = z[2] if minmax else 1.0
        if x * x + y * y >= (1 if minmax else 4):
            return None, (-x, -y, 0.0)[:len(z)]
        if minmax and not 0 < th < 1:
            return None, (0.0, 0.0, 0.5 - th)
        v, gx, gy, gt = x * dB[0] + y * dB[1], dB[0], dB[1], 0.0
        for nx, ny, w in chain:
            h, a, b = lens((x, y), th, 1 - th if minmax else 1.0, nx, ny)
            v += w * h
            gx -= w * b[0]
            gy -= w * b[1]
            gt += w * (hypot(*a) - hypot(*b))
        return v, (gx, gy, gt)[:len(z)]
    z, v, _ = ellipsoid(oracle, (0.0, 0.0, 0.5) if minmax else (0.0, 0.0), 1.12 if minmax else 2.0, tol)
    return v, z


def optimum(kind, a0, b0, a1, b1, K='disc', tol=1e-9):
    """Optimal value of 'makespan', 'minmax' or 'minsum' (minimum over the admissible chains).
    tol does not cover the fixed quadrature on the arc. For touching discs with |p| close to 1 its error in
    the makespan can be about 1e-4; for the instances in data/ it is below 1e-6."""
    r0, r1 = (a0[0] - b0[0], a0[1] - b0[1]), (a1[0] - b1[0], a1[1] - b1[1])
    dA, dB = (a1[0] - a0[0], a1[1] - a0[1]), (b1[0] - b0[0], b1[1] - b0[1])
    if chord_clear(r0, r1, K):
        p, q = hypot(*dA), hypot(*dB)
        return p + q if kind == 'minsum' else max(p, q)
    if kind == 'makespan':
        return min(makespan_chain(c, dA, dB, tol)[0] for c in chains(r0, r1, K, 4))
    return min(lengths_chain(c, dA, dB, kind, tol)[0] for c in chains(r0, r1, K, 12))


def solo(y, b1, a1, K):
    """Shortest path length for B from y to b1 while A rests at a1."""
    return min(map(length, chains((a1[0] - y[0], a1[1] - y[1]), (a1[0] - b1[0], a1[1] - b1[1]), K, 1)))


def flowtime(a0, b0, a1, b1, K='disc'):
    """min over y and order of 2 M((a0,b0),(a1,y)) + d(y,b1). Numerical search over the planar point y:
    the result is the value of a feasible motion up to the inner tolerance, global search is heuristic."""
    neg = K if K == 'disc' else [(-x, -y) for x, y in K]
    best = None
    for A0, B0, A1, B1, body, first in ((a0, b0, a1, b1, K, 'A'), (b0, a0, b1, a1, neg, 'B')):
        def G(y, tol=1e-6):
            return 2 * optimum('makespan', A0, B0, A1, y, body, tol) + solo(y, B1, A1, body)

        def ok(y):
            r = (A1[0] - y[0], A1[1] - y[1])
            if body == 'disc':
                return hypot(*r) >= 2
            return any((u - x) * (r[1] - w) - (v - w) * (r[0] - x) <= 0
                       for (x, w), (u, v) in zip(body, body[1:] + body[:1]))
        U = G(B1)
        reach = U - 2 * hypot(A1[0] - A0[0], A1[1] - A0[1])
        cand = [(U, B1)]
        da, db = hypot(A1[0] - A0[0], A1[1] - A0[1]), hypot(B1[0] - B0[0], B1[1] - B0[1])
        f = min(1.0, da / db) if db > 0 else 1.0     # where B is if both go straight at unit speed
        y = (B0[0] + f * (B1[0] - B0[0]), B0[1] + f * (B1[1] - B0[1]))
        if ok(y):
            cand.append((G(y), y))
        for rad in (.08, .2, .4, .7, 1):
            for k in range(12):
                y = (B1[0] + rad * reach * cos(k * pi / 6 + rad), B1[1] + rad * reach * sin(k * pi / 6 + rad))
                if ok(y):
                    cand.append((G(y, 1e-4), y))
        cand.sort()
        for v, y in cand[:2]:
            v, h = G(y), max(.1, .1 * reach)
            k0 = 0
            while h > 2e-5:             # direct search with a rotating pattern
                for k in range(12):
                    t = k0 + k * pi / 6
                    z = (y[0] + h * cos(t), y[1] + h * sin(t))
                    if body == 'disc' and not ok(z):      # slide along the contact circle
                        d = hypot(z[0] - A1[0], z[1] - A1[1])
                        z = (A1[0] + 2.0000000001 * (z[0] - A1[0]) / d, A1[1] + 2.0000000001 * (z[1] - A1[1]) / d)
                    if ok(z):
                        u = G(z)
                        if u < v - 1e-9:
                            v, y = u, z
                            break
                else:
                    h *= .5
                k0 += 2.399963
            if best is None or v < best[0]:
                best = (v, first, y)
    return best


def arc_step(p, side, g, x):
    """Time and midpoint displacement while the relative position runs on the circle of radius 2 from the
    polar angle g through the angle x (Gauss quadrature of the optimal velocities for the parameter p)."""
    t = mx = my = 0.0
    for z, w in GL4:
        h = g + side * x / 2 * (1 + z)
        nx, ny = -side * sin(h), side * cos(h)
        k = p[1] * nx - p[0] * ny
        s = sqrt(1 - k * k)
        t += x * w / s / 2
        mx -= x * w * ny * k / s / 2
        my += x * w * nx * k / s / 2
    return t, mx, my


class Motion(list):
    """List of samples (time, a, b) that lie on the motion, up to quadrature error.

    Between two samples on an arc both paths are curved. Joining such samples by straight lines makes the
    robots overlap slightly. Use at(t), which follows the arc and keeps the relative position outside
    the interior of K up to rounding."""

    def __init__(self, samples, arcs, p, side):
        super().__init__(samples)
        self.arcs, self.p, self.side = arcs, p, side    # arcs[i]: None for a segment, else (angle, turn)

    def at(self, t):
        """Positions (a, b) at time t."""
        if t <= self[0][0]:
            return self[0][1:]
        if t >= self[-1][0]:
            return self[-1][1:]
        i = next(j for j in range(len(self) - 1) if self[j + 1][0] >= t)
        (s, a, b), (u, c, d) = self[i:i + 2]
        if self.arcs[i] is None:
            f = (t - s) / (u - s)
            return tuple(tuple(x + f * (y - x) for x, y in zip(*z)) for z in ((a, c), (b, d)))
        g, turn = self.arcs[i]
        x = turn * (t - s) / (u - s)
        for _ in range(30):                             # Newton steps for the angle reached at time t
            k = self.p[0] * cos(g + self.side * x) + self.p[1] * sin(g + self.side * x)
            step = (arc_step(self.p, self.side, g, x)[0] - (t - s)) * sqrt(1 - k * k)
            x = min(turn, max(0.0, x - step))
            if abs(step) < 1e-15:
                break
        _, mx, my = arc_step(self.p, self.side, g, x)
        m = ((a[0] + b[0]) / 2 + mx, (a[1] + b[1]) / 2 + my)
        e = (cos(g + self.side * x), sin(g + self.side * x))
        return (m[0] + e[0], m[1] + e[1]), (m[0] - e[0], m[1] - e[1])


def makespan_motion(a0, b0, a1, b1, K='disc', panels=40):
    """Explicit optimal motion for |p| < 1 as a Motion, or None if one robot goes straight or p is too inexact.

    The samples are the start, the ends of all segments and the ends of equal parts of the arc. The
    parameter p is computed numerically, so the last sample misses the goal by a small error. For polygons
    the maximum can be at |p| = 1 although no robot goes straight. Then p does not determine the motion,
    the velocities do not lead to the goal, and the result is None as well (error above 0.001). The same
    can happen for discs that touch at the start or goal when |p| is close to 1: there the motion exists,
    but the numerical p is not accurate enough."""
    r0, r1 = (a0[0] - b0[0], a0[1] - b0[1]), (a1[0] - b1[0], a1[1] - b1[1])
    dA, dB = (a1[0] - a0[0], a1[1] - a0[1]), (b1[0] - b0[0], b1[1] - b0[1])
    routes = chains(r0, r1, K, panels)
    v, p, i = min((makespan_chain(c, dA, dB, 1e-12) + (i,) for i, c in enumerate(routes)), key=lambda z: z[0])
    if v < max(hypot(*dA), hypot(*dB)) + 1e-7:
        return None
    side = 1 - 2 * i
    out, arcs = [(0.0, tuple(a0), tuple(b0))], []

    def add(t, mx, my, r, arc):
        """Append the sample reached after time t with midpoint displacement (mx, my) and a - b = r."""
        s, a, b = out[-1]
        m = ((a[0] + b[0]) / 2 + mx, (a[1] + b[1]) / 2 + my)
        out.append((s + t, (m[0] + r[0] / 2, m[1] + r[1] / 2), (m[0] - r[0] / 2, m[1] - r[1] / 2)))
        arcs.append(arc)

    def straight(edges):
        for nx, ny, w in edges:
            _, a, b = out[-1]
            k = p[1] * nx - p[0] * ny
            s = sqrt(1 - k * k)
            add(w / s / 2, -w * ny * k / s / 2, w * nx * k / s / 2,
                (a[0] - b[0] + w * nx, a[1] - b[1] + w * ny), None)
    if K == 'disc':
        begin, turn = disc_arc(r0, r1, side)
        on = lambda x: (2 * cos(begin + side * x), 2 * sin(begin + side * x))
        straight(segment(r0, on(0)))
        for j in range(panels):
            g = begin + side * turn * j / panels
            add(*arc_step(p, side, g, turn / panels), on(turn * (j + 1) / panels), (g, turn / panels))
        straight(segment(on(turn), r1))
    else:
        straight(routes[i])
    _, a, b = out[-1]
    if max(hypot(a[0] - a1[0], a[1] - a1[1]), hypot(b[0] - b1[0], b[1] - b1[1])) > 1e-3:
        return None
    return Motion(out, arcs, p, side)
