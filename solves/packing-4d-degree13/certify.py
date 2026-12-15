"""Check both archived objectives, both revisions, and the finite axis calculation."""
import argparse
from collections import Counter
from decimal import Decimal, localcontext
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
COUPLED = HERE / "joint" / "numerical"
sys.path.insert(0, str(COUPLED))
import flint
from coupled import Model, arb, ctx, v


def axis():
    counts = Counter(sum(x*x for x in p) for p in product(range(-5, 6), repeat=4))
    moment = [0] * 13
    total = 0
    for j in range(2, 15):
        number = counts[2*j]
        assert number == 8 * sum(i for i in range(1, 2*j+1) if i % 4 and (2*j) % i == 0)
        c = (-1)**j * (j-1) * comb(14, j)
        d = (93**j-1) // (4**j * 2 * number * (j-1)) + 1
        for r in range(13):
            moment[r] += c * j**r
        total += c*c*d
    assert moment == [1] + [0]*12 and total == 18452926500469370242
    print("All 13 moments and multiplicities verified. Cap", total)


def transform():
    # Independent low-degree formulas. Then check the double transform
    # on a selection of even monomials up to weighted degree 26.
    pi = arb.pi()
    s, w, t, one = (1,0,0), (0,1,0), (0,0,1), (0,0,0)
    for key, expected in ((s, {s:-1, one:4/pi}),
                          (w, {w:1, s:-2/pi, one:4/pi**2}),
                          (t, {t:1, s:-1/(2*pi), one:1/pi**2})):
        terms = v.fourier(key)
        assert set(terms) == set(expected)
        for m, x in expected.items():
            assert (terms[m] - x).contains(0)
    for key in (one, s, w, t, (2,1,3), (26,0,0), (0,13,0), (0,0,13), (6,5,5)):
        twice = {}
        for m, x in v.fourier(key).items():
            for n, y in v.fourier(m).items():
                v.add_at(twice, n, x*y)
        assert key in twice
        for n, x in twice.items():
            err = x - int(n == key)
            assert err.contains(0) and abs(err) < arb("1e-55")


def certify(archive, bits):
    for name, count, span, blocks, up, digest in (
        ("ordinary", 147, 964, 20, "0.616858174837933",
         "4da59f02989d2aa5561a86a5c23caf66297b79597e3315de2cb1eba4fec865ff"),
        ("strengthened", 184, 990, 25, "0.616858081527365",
         "28538c56a1d16ce4ce0d4eecfca8a292ddc4ecab7c13824e100dbfd98cb8788e")):
        print("Checking", name, bits, flush=True)
        raw = (COUPLED / (name + "-final.json")).read_bytes()
        assert sha256(raw).hexdigest() == digest
        record = json.loads(raw)
        assert record["strengthened"] == (name == "strengthened")
        assert len(record["free_gram_changes"]) == count
        p = Model(archive, record["strengthened"], bits)
        assert len(p.rows) == span and len(p.blocks) == blocks
        transform()
        # Replay the archive at its own target before any of the free changes.
        original = [[row[:] for row in block] for block in p.blocks]
        delta = p.solve([p.residual])
        p.apply({pos:delta[j, 0] for j, pos in enumerate(p.pos)})
        p.check_coefficients(p.reference)
        for block in p.blocks:
            v.cholesky(block)
        print("Archived objective, Gram signs and transform checks passed.")
        p.blocks = original
        revised = p.certify(record)
        prior = arb.pi()**2/32 * arb(str(p.reference)).sqrt()
        lo = arb(str(Decimal(up) - Decimal("1e-15")))
        assert arb.pi()**2/16 < lo < revised < arb(up) < prior
        print("Archive density", prior.str(40))
        print("Improvement", (prior - revised).str(30))
        print("PASS", name, bits, up, flush=True)


if __name__ == "__main__":
    if not __debug__ or flint.__version__ != "0.8.0":
        raise SystemExit("Use python-flint 0.8.0 with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--bits", type=int, nargs="+", default=[768, 896])
    args = parser.parse_args()
    axis()
    with localcontext() as context:
        context.prec = 150
        for bits in args.bits:
            certify(args.archive, bits)
