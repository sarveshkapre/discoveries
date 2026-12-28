"""Compare the certified seeds with the original decimal subsequence test."""
from pathlib import Path
import re


def digits_in(m, product):
    stream = iter(str(product))
    return all(d in stream for d in str(m))


def main():
    source = Path(__file__).with_name("A185867.lean").read_text(encoding="utf-8")
    data = source.split("def seeds : List ℕ :=", 1)[1].split("]", 1)[0]
    seeds = [int(x) for x in re.findall(r"\d+", data)]
    assert len(seeds) == 37 and seeds == sorted(set(seeds))
    assert all(s % 10 for s in seeds)
    limit = 150_000
    forecast = set()
    for s in seeds:
        m = s
        while m <= limit:
            forecast.add(m)
            m *= 10
    actual = [m for m in range(1, limit + 1)
              if any(digits_in(m, k*m) for k in range(2, 10))]
    assert actual == sorted(forecast)
    assert actual[71] == 7875 and max(m for m in actual if m % 10) == 7875
    assert digits_in(7875, 9 * 7875)
    print(f"All {limit} direct tests passed, {len(actual)} hits. "
          f"37 seeds, a(72) = {actual[71]}.")


if __name__ == "__main__":
    main()
