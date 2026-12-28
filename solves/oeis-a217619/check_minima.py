"""Check the minima by tabulating totients, then scanning every earlier multiple."""
import argparse
from pathlib import Path


def totients(bound):
    phi = list(range(bound + 1))
    for prime in range(2, bound + 1):
        if phi[prime] == prime:
            for value in range(prime, bound + 1, prime):
                phi[value] -= phi[value] // prime
    return phi


def check_file(path, values):
    if path is None:
        return
    checked = 0
    for line in path.read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        i, v = map(int, line.split())
        assert values[i] == v, (path, i, v)
        checked += 1
    print(f"{path.name} matched at {checked} indices")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--a217140", type=Path)
    parser.add_argument("--a217619", type=Path)
    args = parser.parse_args()
    bound = 10000
    # Search up to a fixed multiple and fail if no hit is present.
    phi = totients(106 * bound)
    hits = {}
    for n in range(1, bound + 1):
        hit = next(k for k in range(1, 101) if phi[k * n] == phi[(k + 6) * n])
        p = next(q for q in (5, 7, 11, 13, 17, 19) if (6 * n) % q)
        assert hit == 6 * (p - 1) and hit % 12 == 0, (n, hit, p)
        hits[n] = hit
    print(f"Checked {bound} minima. Observed ratios {sorted(set(hits.values()))}")
    check_file(args.a217140, hits)
    check_file(args.a217619, {n: k // 12 for n, k in hits.items()})


if __name__ == "__main__":
    main()
