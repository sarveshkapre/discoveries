"""A positive control and eight deliberate corruptions of the certificate."""
from copy import deepcopy
from importlib.util import spec_from_file_location, module_from_spec
import json
from pathlib import Path

here = Path(__file__).resolve().parent
spec = spec_from_file_location("uniform", here / "uniform.py")
check = module_from_spec(spec)
spec.loader.exec_module(check)
tables = json.loads((here / "affine.json").read_text())


def expect_failure(label, test):
    try:
        test()
    except AssertionError:
        print("Rejected", label)
        return
    raise RuntimeError("Accepted " + label)


def change_constant(name, delta):
    old = getattr(check, name)
    try:
        setattr(check, name, old + delta)
        expect_failure(name, lambda: check.certify(tables))
    finally:
        setattr(check, name, old)


if __name__ == "__main__":
    check.certify(tables)
    corrupted = deepcopy(tables)
    corrupted[0][0][10] -= 1
    expect_failure("wrong first gap", lambda: check.certify(corrupted))
    corrupted = deepcopy(tables)
    corrupted[1][0].pop()
    expect_failure("truncated row", lambda: check.certify(corrupted))
    corrupted = deepcopy(tables)
    corrupted[0][0][11] += 12
    expect_failure("slope invisible at r = 0", lambda: check.certify(corrupted))
    # A wrong residue, the wrong last hole, a missing exception and
    # an incorrect distant mark must all fail without changing the rows.
    for name, diff in (("H0", 6), ("H", 1), ("E", 12), ("M", 12), ("far_reset", -12)):
        change_constant(name, diff)
    print("All eight corruptions rejected")
