"""Compare division with the proposed linear law, using arbitrary-size integers."""

from pathlib import Path
from sys import argv


def check(count):
    terms = [4, 8]
    while len(terms) < count:
        q, r = divmod(terms[-1] ** 2, terms[-2])
        term = q + 1  # Also when r = 0.
        if not 0 <= r < terms[-2]:
            raise ArithmeticError("unexpected remainder")
        if len(terms) >= 4:
            w, x, y, z = terms[-4:]
            predicted = 3*z - 2*y + x - w
            if predicted != term:
                raise ValueError(f"Recurrence failed at n = {len(terms)}")
        terms.append(term)
    print(f"Verified strict-division terms through n = {count - 1}.")
    return terms


def check_table(path, terms):
    rows = [s.split() for s in Path(path).read_text().splitlines()
            if s.strip() and not s.lstrip().startswith("#")]
    if len(rows) != 1001:
        raise ValueError("Expected indices 0 through 1000")
    for n, (index, value) in enumerate(rows):
        if int(index) != n or int(value) != terms[n]:
            raise ValueError(f"Table mismatch at n = {n}")
    print("All 1,001 table entries agree.")


if __name__ == "__main__":
    values = check(5001)
    if len(argv) == 2:
        check_table(argv[1], values)
