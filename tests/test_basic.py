"""Short tests of the formulas against values known by hand."""
import os
import sys
import unittest
from math import hypot, pi

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src'))
from direct import optimise, separation                                  # noqa: E402
from formula import chains, flowtime, length, makespan_motion, optimum   # noqa: E402

SWAP = ((-1, 0), (1, 0), (1, 0), (-1, 0))
CROSS = ((0, 0), (4, 0), (4, 3), (0, 3))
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

    def test_route_length(self):
        c = chains((-2, 0), (2, 0))
        self.assertEqual(len(c), 2)
        for r in c:
            self.assertAlmostEqual(length(r), 2 * pi, 9)

    def test_explicit_motion(self):
        path = makespan_motion(*CROSS)
        for (s, a, b), (t, c, d) in zip(path, path[1:]):
            self.assertAlmostEqual(hypot(c[0] - a[0], c[1] - a[1]), t - s, 12)
            self.assertAlmostEqual(hypot(d[0] - b[0], d[1] - b[1]), t - s, 12)
            self.assertGreater(hypot(c[0] - d[0], c[1] - d[1]), 2 - 1e-4)
        self.assertLess(hypot(path[-1][1][0] - 4, path[-1][1][1] - 3), 1e-4)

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
