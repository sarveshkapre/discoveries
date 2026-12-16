"""Small exhaustive and negative tests. Run with python3 -B test_cases.py."""
from itertools import combinations_with_replacement
from unittest import TestCase, main
from check_trace import inspect
from tree_cases import (centroid_codes, graph, peel, place, profiles,
                        signature, trees)


class TreeTests(TestCase):
    def test_generators(self):
        for n, total in enumerate((1, 1, 2, 3, 6, 11, 23, 47, 106), 2):
            first = {signature(graph(t)) for t in trees(n)}
            self.assertEqual(len(first), total)
            self.assertEqual(first, set(centroid_codes(n)))

    def test_prefix_cover(self):
        # Direct degree lists, independent of the prefix traversal.
        for k in (6, 7, 8):
            for tests in (((2, 3, 4), (3, 3, 3)), ((1, 2, 3), (2, 4, 5))):
                length = max(b for p, b, d in tests)
                checked = 0
                for seq in combinations_with_replacement(range(k), k):
                    for p, b, d in tests:
                        good = [x for x in seq if x >= d]
                        if sum(good) > peel(k, len(good), p, b):
                            break
                    else:
                        pref = seq[::-1][:length]
                        rows = profiles(k, sum(seq), seq[-1], tests)
                        self.assertTrue(any(all(a <= b for a, b in zip(row, pref)) for row in rows))
                        checked += 1
                self.assertGreater(checked, 20)

    def test_greedy_boundary(self):
        # Two high images. One must meet both lows, one only a single low.
        shape = ((2, ((0,1), (1,))),)
        self.assertTrue(place(7, shape, (5,3)))
        self.assertFalse(place(7, shape, (5,2)))

    def test_refuse_incomplete(self):
        cases = b"1\n0 3 3 3 0 1 1 2\n"
        ok = b"0 3 3 3 closed 1 0\n"
        self.assertEqual(inspect(3, cases, ok)['cycle_cases'], 1)
        for wrong in (b'', ok+ok, ok.replace(b'closed', b'open'),
                      ok.replace(b'closed', b'limit'), b'1'+ok[1:]):
            with self.assertRaises(ValueError):
                inspect(3, cases, wrong)
        with self.assertRaises(ValueError):
            inspect(3, b'2'+cases[1:]+cases[2:], ok+ok)


if __name__ == '__main__':
    main()
