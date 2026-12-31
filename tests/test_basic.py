"""Short tests of the formulas against values known by hand."""
import os
import sys
import unittest
from math import cos, hypot, pi, sin
from decimal import Decimal
from fractions import Fraction as Q

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from direct import optimise, separation, cost                                  # noqa: E402
from formula import segment, solo, chains, chord_clear, flowtime, length, makespan_motion, optimum   # noqa: E402

SWAP = ((-1, 0), (1, 0), (1, 0), (-1, 0))
CROSS = ((0, 0), (4, 0), (4, 3), (0, 3))
SQUARE = [(-2, -2), (2, -2), (2, 2), (-2, 2)]
DIAMOND = [(4, 0), (0, 3), (-4, 0), (0, -3)]


class Basic(unittest.TestCase):
    def test_stationary_disc(self):
        self.assertAlmostEqual(flowtime((0, 0), (-3, 0), (0, 0), (-18, 0))[0], 15, 7)

    def test_short_edge_and_contact(self):
        h = 2.0 ** -42
        body = [(-1, -1+h), (0, -1), (h, -1), (1, -1+h), (1, 1), (-1, 1)]
        self.assertFalse(chord_clear((-2, 0), (2, 0), body))
        self.assertTrue(chord_clear((-2, -1), (2, -1), body))
        self.assertGreaterEqual(optimum('makespan', *SWAP, K=body), 5**.5 - 1e-9)
        self.assertTrue(chord_clear((-1, 2), (1, 2), 'disc'))
        self.assertFalse(chord_clear((-1, 2-h), (1, 2-h), 'disc'))

    def test_positive_segments_and_scale(self):
        for k in (-670, -54, 0, 600):
            h = 2.**k
            box = [(-h,-h), (h,-h), (h,h), (-h,h)]
            p, q, o = (-4*h,0), (4*h,0), (0,0)
            self.assertFalse(chord_clear(p,q,box))
            self.assertLess(separation(p,q,box)[0], 0)
            for route in chains(p,q,box):
                self.assertEqual(len(route), 3)
                self.assertAlmostEqual(length(route)/h, 2+2*10**.5, 12)
            # B can reach (0,-h) before A reaches the square and wait.
            for kind in ('makespan', 'minmax'):
                value = optimum(kind,p,o,q,o,box,tol=h*1e-7)
                self.assertGreaterEqual(value, 8*h)
                self.assertAlmostEqual(value/h, 8, 6)
            # A floor alone cannot recover this detour with a fixed midpoint.
            v = optimum('makespan',(-2*h,0),(2*h,0),(2*h,0),(-2*h,0),box,tol=h*1e-7)
            self.assertAlmostEqual(v/h, 1+10**.5, 7)
        self.assertEqual(len(segment((0,0),(5e-324,0))),1)

    def test_exact_predicates(self):
        # An exact-ratio scalar with no built-in arithmetic.
        class Ratio:
            def __init__(self, x):
                self.x = x
            def as_integer_ratio(self):
                return self.x, 1
        for cast in (int, float, Q, Decimal, Ratio):
            p, q = (cast(-30000),cast(1)), (cast(30000),cast(2))
            self.assertFalse(chord_clear(p,q,'disc'))
            self.assertLess(separation(p,q,'disc')[0], 0)
        h = Q(1,2**100)
        for body in ('disc', SQUARE):
            self.assertFalse(chord_clear((-4,2-h),(4,2-h),body))
            self.assertTrue(chord_clear((-4,2),(4,2),body))
            self.assertTrue(chord_clear((-4,2+h),(4,2+h),body))
            self.assertEqual(separation((-4,2),(4,2),body)[0], 0)
        # A subtraction in binary64 would replace this near tangent by contact.
        a, b, c = (-4.,2.), (0.,2.**-100), (4.,2.)
        self.assertLess(cost('makespan',[(a,b),(c,b)],1,'disc')[1],0)
        self.assertFalse(chord_clear((0,0),(0,0),'disc'))

    def test_optional_numpy(self):
        try:
            import numpy as np
        except ImportError:
            self.skipTest('NumPy unavailable')
        with np.errstate(all='raise'):
            for T in (np.int32,np.int64,np.float16,np.float32,np.float64,np.longdouble):
                p,q = (T(-30000),T(1)),(T(30000),T(2))
                self.assertFalse(chord_clear(p,q,'disc'))
                self.assertLess(separation(p,q,'disc')[0], 0)
            # Neither subtract in the original width nor round the inputs
            # to float before differencing.
            x = 2**63
            for T, left, right in ((np.int64,-x,x-1),(np.uint64,x+7,x+2)):
                a,b,c = (T(left),T(4)),(T(0),T(0)),(T(right),T(4))
                v = optimum('makespan',a,b,c,b)
                self.assertGreaterEqual(Q(v), abs(right-left))
                self.assertLessEqual(v, float(abs(right-left))+1.)
            square = np.array(SQUARE,dtype=np.int64)
            self.assertFalse(chord_clear((-2,0),(2,0),square))
            self.assertEqual([len(c) for c in chains((-2,0),(2,0),square)], [3,3])

    def test_displacement_rounded_up(self):
        # sqrt(13) rounds down to nearest binary64.
        a,b,c = (4,0),(0,0),(6,3)
        for kind in ('makespan','minmax','minsum'):
            self.assertGreaterEqual(Q(optimum(kind,a,b,c,b))**2,13)
        self.assertGreaterEqual(Q(solo(a,c,b,'disc'))**2,13)
        self.assertGreaterEqual(Q(cost('makespan',[(a,b),(c,b)],1,'disc')[0])**2,13)

    def test_meeting_point_and_large_translation(self):
        x = 2**60
        a, b, d = (x, 0), (x+3, 0), (x+18, 0)
        value, first, y = flowtime(a, b, a, d)
        self.assertEqual((value, first, y), (15., 'A', b))
        self.assertTrue(chord_clear((y[0]-x, y[1]),(y[0]-x, y[1]),'disc'))

    def test_small_curved_gap(self):
        x, y = 262143 / 262145, 1024 / 262145
        args = ((x, y), (-x, -y), (x, -y), (-x, y))
        gap = optimum('makespan', *args) - 2*y
        self.assertTrue(0 < gap < 1e-7)
        self.assertIsNone(makespan_motion(*args))

    def test_exact_contact_and_inward_rounding(self):
        for n in (512,256,128):
            u = Q(1,n)
            x,y = (1-u*u)/(1+u*u), 2*u/(1+u*u)
            args = ((x,y),(-x,-y),(x,-y),(-x,y))
            self.assertIs(makespan_motion(*args) is None, n == 512)
            if n != 512:
                # Both rounded coordinates together put the endpoint
                # strictly inside the forbidden disc.
                rounded = [tuple(map(float,p)) for p in args]
                self.assertLess(Q(float(x))**2 + Q(float(y))**2, 1)
                self.assertRaises(ValueError, optimum, 'makespan', *rounded)

    def test_touching_swap(self):
        self.assertAlmostEqual(optimum('makespan', *SWAP), pi, 7)
        self.assertAlmostEqual(optimum('minmax', *SWAP), pi, 7)
        self.assertAlmostEqual(flowtime(*SWAP)[0], 2 * pi, 6)

    def test_crossing(self):
        self.assertAlmostEqual(optimum('minmax', *CROSS), 5, 6)
        self.assertGreater(optimum('makespan', *CROSS), 29 ** .5)

    def test_published_instance(self):
        # arXiv:1801.01689, Fig. 20: their motion has makespan 4.16...
        self.assertAlmostEqual(optimum('makespan', (-2, 0), (0, 0), (2, 0), (0, 0)), 4.156664, 5)

    def test_diamond(self):
        # Rational primal and dual solutions exist: value 25/4.
        self.assertAlmostEqual(optimum('makespan', *CROSS, K=DIAMOND), 6.25, 7)

    def test_endpoints_inside_edges(self):
        # Both endpoints lie inside edges, so the convex hull alone does not list them as vertices.
        r0, r1 = (0, -2), (0, 2)
        c = chains(r0, r1, SQUARE)
        self.assertEqual([[(x * w, y * w) for x, y, w in r] for r in c],
                         [[(2, 0), (0, 4), (-2, 0)], [(-2, 0), (0, 4), (2, 0)]])
        # One endpoint inside an edge, the other a vertex, outside, or inside an adjacent edge.
        for r1, want in (((2, 2), (6, 10)), ((0, 3), (6 + 5 ** .5,) * 2), ((2, 1), (5, 11))):
            for p, q in ((r0, r1), (r1, r0)):
                for z, v in zip(sorted(map(length, chains(p, q, SQUARE))), want):
                    self.assertAlmostEqual(z, v, 12)
        self.assertAlmostEqual(optimum('makespan', (0, -1), (0, 1), (0, 1), (0, -1), SQUARE), 4, 7)
        self.assertRaises(ValueError, chains, (0, -1), (0, 2), SQUARE)

    def test_route_length(self):
        c = chains((-2, 0), (2, 0))
        self.assertEqual(len(c), 2)
        for r in c:
            self.assertAlmostEqual(length(r), 2 * pi, 9)

    def test_explicit_motion(self):
        path = makespan_motion(*CROSS)
        self.assertAlmostEqual(path[-1][0], optimum('makespan', *CROSS), 5)
        self.assertLess(hypot(path[-1][1][0] - 4, path[-1][1][1] - 3), 1e-4)
        self.assertLess(hypot(path[-1][2][0], path[-1][2][1] - 3), 1e-4)

    def test_no_motion_that_misses_the_goal(self):
        # The maximum is at p = (4/5, -3/5). Its value 5 is larger than both displacements.
        I = ((-2, 0), (0, 0), (2, -1), (-1, -2))
        self.assertAlmostEqual(optimum('makespan', *I, K=SQUARE), 5, 6)
        self.assertIsNone(makespan_motion(*I, K=SQUARE))

    def test_no_overlap_between_samples(self):
        # Straight lines between the samples of the touching swap would overlap; the motion must not.
        for I in (SWAP, CROSS):
            path = makespan_motion(*I)
            n = 5000
            q = [path.at(path[-1][0] * k / n) for k in range(n + 1)]
            q += [path.at((s[0] + u[0]) / 2) for s, u in zip(path, path[1:])]
            self.assertGreater(min(hypot(a[0] - b[0], a[1] - b[1]) for a, b in q), 2 - 1e-12)
            for z, w in zip(q[:n], q[1:n + 1]):
                for i in (0, 1):
                    step = hypot(w[i][0] - z[i][0], w[i][1] - z[i][1])
                    self.assertLess(abs(step * n / path[-1][0] - 1), 1e-6)
            for s, a, b in path:
                for x, y in zip(path.at(s), (a, b)):
                    self.assertLess(hypot(x[0] - y[0], x[1] - y[1]), 1e-12)

    def test_swap_follows_the_circle(self):
        path = makespan_motion(*SWAP)
        side = path.at(pi / 2)[0][1]
        self.assertAlmostEqual(abs(side), 1, 9)
        for k in range(101):
            a, b = path.at(pi * k / 100)
            for z, f in ((a, -1), (b, 1)):
                self.assertAlmostEqual(z[0], f * cos(pi * k / 100), 9)
                self.assertAlmostEqual(z[1], -f * side * sin(pi * k / 100), 9)

    def test_direct_search_is_above_formula(self):
        for kind in ('makespan', 'minmax'):
            v = optimise(kind, *CROSS, levels=1)[0][-1]
            self.assertGreater(v, optimum(kind, *CROSS) - 1e-6)
            self.assertLess(v, 1.01 * optimum(kind, *CROSS))

    def test_separation_detects_overlap(self):
        self.assertLess(separation((-3, 0), (3, 0), 'disc')[0], -1.9)
        self.assertLess(separation((-5, 0), (5, 0), DIAMOND)[0], -1)
        self.assertGreater(separation((-5, 4), (5, 4), DIAMOND)[0], 0)


if __name__ == '__main__':
    unittest.main()
