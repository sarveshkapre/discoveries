"""Small controls for the chart and elimination certificates. Python 3.9+."""
import csv
import io
import unittest
import contextlib
from pathlib import Path

import determinant
import verify

root = Path(__file__).resolve().parent

def run(rows):
    with contextlib.redirect_stdout(io.StringIO()) as report:
        verify.certify(iter(csv.reader(rows)),3,5)
    return report.getvalue()

class Controls(unittest.TestCase):
    def setUp(self):
        self.data=(root/'charts.csv').read_text(encoding='ascii').splitlines()[1:5]

    def test_sizes(self):
        self.assertEqual(run(self.data),'3 6\n5 50\n')

    def test_length(self):
        for bad in [self.data[:-1], self.data+self.data[:1]]:
            with self.assertRaises(ValueError):run(bad)

    def test_column_mutations(self):
        for i,bad in enumerate(('1','2','9','2','9999','-1')):
            row=self.data[0].split(',')
            row[i]=bad
            with self.subTest(i=i), self.assertRaises(ValueError):
                run([','.join(row)]+self.data[1:])

    def test_degenerate_field(self):
        # Primitive fifth root 3 in F_11, but this crossing is singular.
        with self.assertRaisesRegex(ValueError,'singular'):
            verify.cells(5,1,11,3)

    def test_denominator(self):
        cols=((1,0),(0,1))
        self.assertEqual(determinant.restrict(cols,(6,29)),((-29,),(6,)))
        with self.assertRaisesRegex(ValueError,'division'):
            determinant.restrict(cols,(29,31))

    def test_anchor_mutation(self):
        with self.assertRaisesRegex(ValueError,'missing term'):
            determinant.verify(iter(['812345678 1 0']))

if __name__=='__main__':
    unittest.main()
