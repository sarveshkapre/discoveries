"""Expose the 300 constituents in the integral basis h = 300n+r.

Seven values determine each sextic. The check compares two constructions,
one via the radix rows and another by the dot-product evaluator.
"""
from math import comb
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_affine_cover import canonical_rows, read_data, sixth_rows
from quasiperiod import constituent
from seventh import EXCEPTIONS, ROOT, seventh


def coefficients():
    source = tuple(sixth_rows())
    digits = dict(read_data(ROOT / "fitted_digits.tsv"))
    for r in range(300):
        p = constituent(r, canonical_rows(r, source)[1:] + [digits[r]])
        c = [sum(comb(j, i) * r**(j-i) * 300**i * p[j] for j in range(i, 7))
             for i in range(7)]
        assert all(x.denominator == 1 for x in c)
        c = tuple(map(int, c))
        for n in range(1, 8):
            assert sum(x * n**i for i, x in enumerate(c)) == seventh(300*n+r)
        if r and r not in EXCEPTIONS:
            assert c[0] == seventh(r)
        elif r:
            assert c[0] != seventh(r)
        yield c


def build():
    rows = list(coefficients())
    assert len(EXCEPTIONS) == 42 and max(EXCEPTIONS) == 91
    assert rows[91][0] == 40367109492
    assert len(rows) == 300
    prelude = """import Mathlib

/- Each row contains the coefficients in increasing powers of n for h = 300n+r.
   The sparse correction list gives the 42 exceptional values at n = 0.
   Run tables.py to check both tables against the digit evaluator. -/
namespace Seventh

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  deriving Inhabited

def rows : List Row := [
"""
    text = prelude + ",\n".join("  ⟨" + ", ".join(map(str, row)) + "⟩"
                                   for row in rows)
    text += "]\n\ndef corrections : List (ℕ × ℤ) := [\n"
    text += ",\n".join("  (" + str(h) + ", " + str(x) + ")"
                        for h, x in sorted(EXCEPTIONS.items()))
    return text + "]\n\nend Seventh\n"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    expected = build()
    if sys.argv[1:] == ["--print"]:
        print(expected, end="")
    else:
        assert not sys.argv[1:]
        assert expected == (ROOT / "SeventhRows.lean").read_text()
        print("All 300 integral rows and 42 corrections match SeventhRows.lean.")
