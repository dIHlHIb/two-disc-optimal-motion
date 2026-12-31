"""Exact formulas for optimal motions of two translating convex robots (standard library only).

Relative position r = a - b must stay outside the interior of a convex body K:
the disc of radius 2 for two unit discs, or a convex polygon (counterclockwise vertices).
A chain is a list of (nx, ny, weight): unit tangent directions with arclength weights.
"""
from fractions import Fraction
from math import atan2, cos, fsum, hypot, isfinite, ldexp, pi, sin, sqrt
from operator import index
from struct import pack, unpack

GL4 = [(-0.8611363115940526, 0.3478548451374538), (-0.3399810435848563, 0.6521451548625461),
       (0.3399810435848563, 0.6521451548625461), (0.8611363115940526, 0.3478548451374538)]


def _number(x):
    """Lift scalars before arithmetic, including before subtraction or negation.

    Fraction(np.int64(...)) can retain a fixed-width numerator. Rebuild both
    parts as Python integers, even for already constructed rational inputs.
    """
    if type(x) is Fraction and type(x.numerator) is type(x.denominator) is int:
        return x
    if hasattr(x, 'as_integer_ratio'):
        n, d = x.as_integer_ratio()
        return Fraction(index(n), index(d))
    if hasattr(x, 'numerator') and hasattr(x, 'denominator'):
        return Fraction(index(x.numerator), index(x.denominator))
    return Fraction(index(x))


def _point(p):
    return _number(p[0]), _number(p[1])


def _body(K):
    if isinstance(K, str):
        if K != 'disc':
            raise ValueError('expected disc or a CCW convex polygon')
        return K
    return [_point(v) for v in K]


def _delta(p, q):
    a, b = _point(p), _point(q)
    return a[0] - b[0], a[1] - b[1]


def _up(d):
    # The next positive binary64, also on Python 3.8.
    return unpack('>d', pack('>Q', unpack('>Q', pack('>d', d))[0] + 1))[0]


def _distance(v):
    """A float no smaller than the exact Euclidean norm."""
    x, y = _point(v)
    square = x*x + y*y
    d = hypot(x, y)
    while isfinite(d) and Fraction(d)**2 < square:
        d = _up(d)
    if not isfinite(d):
        raise OverflowError('displacement outside the floating-point range')
    return d


def _floor(dA, dB, total=False):
    a, b = _distance(dA), _distance(dB)
    if not total:
        return max(a, b)
    d = a + b
    if not isfinite(d):
        raise OverflowError('total outside the floating-point range')
    if Fraction(d) < Fraction(a) + Fraction(b):
        d = _up(d)
    if not isfinite(d):
        raise OverflowError('total outside the floating-point range')
    return d


def segment(p, q):
    x, y = _delta(q, p)
    if not x and not y:
        return []
    d = _distance((x, y))
    # Normalize separately for subnormal lengths.
    m = max(abs(x), abs(y))
    u, v = float(x/m), float(y/m)
    n = hypot(u, v)
    return [(u/n, v/n, d)]


def _cross(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def chord_clear(r0, r1, K):
    """Exact interior test for the supplied relative coordinates. Contact is allowed."""
    p, q, K = _point(r0), _point(r1), _body(K)
    if K == 'disc':
        dx, dy = q[0] - p[0], q[1] - p[1]
        n = dx*dx + dy*dy
        t = 0 if not n else max(0, min(1, -(p[0]*dx + p[1]*dy) / n))
        return (p[0] + t*dx)**2 + (p[1] + t*dy)**2 >= 4
    # Intersect the strict inside intervals along the segment. An absolute
    # tolerance on the cross product depends on the length of the edge.
    lo, hi = 0, 1
    a = K[-1]
    for b in K:
        if a == b:
            continue
        start, end = _cross(a, b, p), _cross(a, b, q)
        a = b
        if max(start, end) <= 0:
            return True
        if start <= 0:
            lo = max(lo, start / (start - end))
        elif end <= 0:
            hi = min(hi, start / (start - end))
    return lo >= hi


def disc_arc(r0, r1, side):
    """Route around the disc of radius 2: polar angle at which its arc begins, and the angle it turns.
    side is 1 for counterclockwise and -1 for clockwise."""
    p, q = _point(r0), _point(r1)
    t0 = atan2(p[1], p[0])
    # Use det and dot to preserve small turns across the angle branch cut.
    det = p[0]*q[1] - p[1]*q[0]
    dot = p[0]*q[0] + p[1]*q[1]
    scale = max(abs(det), abs(dot)) or 1
    turn = atan2(side*det/scale, dot/scale) % (2*pi)
    a, b = (atan2(_tangent_length(r), 2) for r in (p, q))
    return t0 + side*a, max(0.0, turn - a - b)


def _tangent_length(r):
    # Avoid cancellation when an endpoint is very close to contact.
    x, y = r
    square = x*x + y*y - 4
    if square < 0:
        raise ValueError('relative position is inside the disc')
    if not square:
        return 0.
    k = (square.numerator.bit_length() - square.denominator.bit_length()) // 2
    d = ldexp(sqrt(square / (Fraction(2)**(2*k))), k)
    return d or _up(0.)


def _tangent(r, angle, side):
    d = _tangent_length(r)
    return [(-side*sin(angle), side*cos(angle), d)] if d else []


def keep_vertex(hull, q):
    """Restore an endpoint on an edge of the convex hull."""
    hull, q = list(map(_point, hull)), _point(q)
    if q in hull:
        return hull
    for i, (a, b) in enumerate(zip(hull, hull[1:] + hull[:1])):
        if _cross(a, b, q) == 0 and all(min(u,v) <= x <= max(u,v) for x,u,v in zip(q,a,b)):
            return hull[:i+1] + [q] + hull[i+1:]
    raise ValueError('relative position %r is inside K' % (q,))


def chains(r0, r1, K='disc', panels=6):
    """The straight chain if the chord is clear, else the two boundary chains of conv(K, r0, r1)."""
    r0, r1, K = _point(r0), _point(r1), _body(K)
    if chord_clear(r0, r1, K):
        return [segment(r0, r1)]
    if K == 'disc':
        out = []
        for side in (1, -1):
            begin, turn = disc_arc(r0, r1, side)
            c = _tangent(r0, begin, side)
            h = turn / panels / 2
            for k in range(panels):
                for x, w in GL4:
                    g = begin + side * h * (2 * k + 1 + x)
                    c.append((-side * sin(g), side * cos(g), 2 * h * w))
            out.append(c + _tangent(r1, begin + side * turn, side))
        return out
    pts = sorted(set([r0, r1] + K))
    hull = []
    for run in (pts, pts[::-1]):
        part = []
        for p in run:
            while len(part) > 1 and _cross(part[-2], part[-1], p) <= 0:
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
    return fsum(w for _, _, w in chain)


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


def _scaled(solver, chain, dA, dB, tol, total=False):
    # Keep ellipsoid products away from underflow/overflow. All three
    # functionals are homogeneous of degree one in the lengths.
    dA, dB = _point(dA), _point(dB)
    lower = _floor(dA, dB, total)
    scale = max([lower] + [w for _, _, w in chain]) or 1.0
    if not isfinite(scale):
        raise OverflowError('chain outside the floating-point range')
    c = [(x, y, w / scale) for x, y, w in chain]
    a, b = [tuple(float(x) / scale for x in v) for v in (dA, dB)]
    value, dual = solver(c, a, b, max(1e-15, float(tol) / scale))
    if not isfinite(value * scale):
        raise ArithmeticError('nonfinite numerical optimum')
    return max(lower, value * scale), dual


def makespan_chain(chain, dA, dB, tol=1e-9):
    return _scaled(_makespan, chain, dA, dB, tol)


def _makespan(chain, dA, dB, tol=1e-9):
    """max_{|p|<=1} p.C + (1/2) int sqrt(1 - (p.nu)^2) ds; returns (value, p)."""
    cx, cy = (dA[0] + dB[0]) / 2, (dA[1] + dB[1]) / 2

    def oracle(p):
        x, y = p
        if x * x + y * y >= 1:
            return None, (-x, -y)
        v, gx, gy = x * cx + y * cy, cx, cy
        for nx, ny, w in chain:
            t = y * nx - x * ny
            if abs(t) >= 1:
                return None, (-x, -y)
            s = sqrt(1 - t * t)
            v += w * s / 2
            k = w * t / s / 2
            gx += k * ny
            gy -= k * nx
        return v, (gx, gy)
    p, v, _ = ellipsoid(oracle, (0.0, 0.0), 1.0, tol)
    return v, p


def lengths_chain(chain, dA, dB, kind, tol=1e-9):
    def solve(c, a, b, eps):
        return _lengths(c, a, b, kind, eps)
    return _scaled(solve, chain, dA, dB, tol, kind == 'minsum')


def _lengths(chain, dA, dB, kind, tol):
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
    r0, r1 = _delta(a0, b0), _delta(a1, b1)
    dA, dB = _delta(a1, a0), _delta(b1, b0)
    K = _body(K)
    if chord_clear(r0, r1, K):
        return _floor(dA, dB, kind == 'minsum')
    if kind == 'makespan':
        return min(makespan_chain(c, dA, dB, tol)[0] for c in chains(r0, r1, K, 4))
    return min(lengths_chain(c, dA, dB, kind, tol)[0] for c in chains(r0, r1, K, 12))


def solo(y, b1, a1, K):
    """Shortest path length for B from y to b1 while A rests at a1."""
    routes = chains(_delta(a1, y), _delta(a1, b1), K, 1)
    return max(_distance(_delta(b1, y)), min(map(length, routes)))


def flowtime(a0, b0, a1, b1, K='disc'):
    """min over y and order of 2 M((a0,b0),(a1,y)) + d(y,b1). Numerical search over the planar point y:
    The local search is heuristic. The inner tolerance excludes rounding and quadrature error."""
    a0, b0, a1, b1 = map(_point, (a0, b0, a1, b1))
    K = _body(K)
    lower = _floor(_delta(a1, a0), _delta(b1, b0), True)
    neg = K if K == 'disc' else [(-x, -y) for x, y in K]
    best = None
    for A0, B0, A1, B1, body, first in ((a0, b0, a1, b1, K, 'A'), (b0, a0, b1, a1, neg, 'B')):
        def G(y, tol=1e-6):
            return 2 * optimum('makespan', A0, B0, A1, y, body, tol) + solo(y, B1, A1, body)

        def ok(y):
            r = _delta(A1, y)
            return chord_clear(r, r, body)
        U = G(B1)
        if not isfinite(U):
            raise OverflowError('arrival time outside the floating-point range')
        reach = max(0., U - 2 * _distance(_delta(A1, A0)))
        cand = [(U, B1)]
        da, db = hypot(A1[0] - A0[0], A1[1] - A0[1]), hypot(B1[0] - B0[0], B1[1] - B0[1])
        f = min(1.0, da / db) if db > 0 else 1.0     # where B is if both go straight at unit speed
        y = tuple(u + Fraction(f) * (v - u) for u, v in zip(B0, B1))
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
                        dx, dy = _delta(z, A1)
                        d = hypot(dx, dy)
                        if d == 0:
                            continue  # No radial direction at the centre.
                        z = (A1[0] + 2.0000000001 * dx / d, A1[1] + 2.0000000001 * dy / d)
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
    # Do not round a feasible rational meeting point into the interior.
    return max(lower, best[0]), best[1], best[2]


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
    """Numerical motion for |p| < 1. A time gap below 1e-7 or endpoint error above 0.001 gives None.
    The time cutoff can also suppress a strictly curved optimum.

    The samples are the start, the ends of all segments and the ends of equal parts of the arc. The
    parameter p is computed numerically, so the last sample misses the goal by a small error. For polygons
    the maximum can be at |p| = 1 although no robot goes straight. Then p does not determine the motion,
    the velocities do not lead to the goal, and the result is None as well (error above 0.001). The same
    can happen for discs that touch at the start or goal when |p| is close to 1: there the motion exists,
    but the numerical p is not accurate enough."""
    r0, r1 = _delta(a0, b0), _delta(a1, b1)
    dA, dB = _delta(a1, a0), _delta(b1, b0)
    K = _body(K)
    routes = chains(r0, r1, K, panels)
    v, p, i = min((makespan_chain(c, dA, dB, 1e-12) + (i,) for i, c in enumerate(routes)), key=lambda z: z[0])
    lower = _floor(dA, dB)
    if v - lower < 1e-7 or hypot(*p) >= 1:
        return None
    side = 1 - 2 * i
    out, arcs = [(0.0, _point(a0), _point(b0))], []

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
        straight(_tangent(r0, begin, side))
        for j in range(panels):
            g = begin + side * turn * j / panels
            add(*arc_step(p, side, g, turn / panels), on(turn * (j + 1) / panels), (g, turn / panels))
        straight(_tangent(r1, begin + side * turn, side))
    else:
        straight(routes[i])
    t, a, b = out[-1]
    if not isfinite(t) or t < max(lower, _floor(_delta(a, a0), _delta(b, b0))):
        return None
    if max(_distance(_delta(a, a1)), _distance(_delta(b, b1))) > 1e-3:
        return None
    return Motion(out, arcs, p, side)
