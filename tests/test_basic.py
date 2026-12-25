"""Short tests of the formulas against values known by hand."""
import os
import sys
import unittest
from math import cos, hypot, pi, sin

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from direct import optimise, separation                                  # noqa: E402
from formula import chains, flowtime, length, makespan_motion, optimum   # noqa: E402

SWAP = ((-1, 0), (1, 0), (1, 0), (-1, 0))
CROSS = ((0, 0), (4, 0), (4, 3), (0, 3))
SQUARE = [(-2, -2), (2, -2), (2, 2), (-2, 2)]
DIAMOND = [(4, 0), (0, 3), (-4, 0), (0, -3)]


class Basic(unittest.TestCase):
    def test_touching_swap(self):
        self.assertAlmostEqual(optimum('makespan', *SWAP), pi, 7)
        self.assertAlmostEqual(optimum('minmax', *SWAP), pi, 7)
        self.assertAlmostEqual(flowtime(*SWAP)[0], 2 * pi, 6)

    def test_crossing(self):
        self.assertAlmostEqual(optimum('minmax', *CROSS), 5, 6)
        self.assertGreater(optimum('makespan', *CROSS), 29 ** .5)

    def test_published_instance(self):
        # Demaine et al., arXiv:1801.01689, Fig. 20: their motion has makespan 4.16...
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
