"""Apply the residue certificates to pairwise distinct integer endpoints in [0,64]."""
import itertools
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sieve import analyze, certificate, normalized_forms


def pairings(points):
    if not points:
        yield ()
        return
    for j in range(1, len(points)):
        for rest in pairings(points[1:j] + points[j + 1:]):
            yield ((points[0], points[j]),) + rest


@lru_cache(None)
def certified(prime, representative):
    return certificate(representative, prime, range(3, 5)) != 0


def main():
    # Re-establish the five all-diagram prime certificates before using them.
    primes = (41, 31, 19, 17, 11)
    for prime in primes:
        if analyze(prime, range(2, 5)).get(0, 0):
            raise ValueError(f"inconclusive diagram at {prime}")
    sets_requiring_check = 0
    pairing_checks = 0
    for span in range(41, 65):
        for interior in itertools.combinations(range(1, span), 4):
            points = (0,) + interior + (span,)
            if any(len({e % p for e in points}) == 6 for p in primes):
                continue
            sets_requiring_check += 1
            for pairs in pairings(points):
                pairing_checks += 1
                for prime in (67, 71, 73, 79):
                    key = min(normalized_forms(pairs, prime))
                    if certified(prime, key):
                        break
                else:
                    raise ValueError(f"inconclusive: {pairs}")
    print(f"Common shifts removed. Six distinct integer endpoints in [0,64].")
    print(f"Survived the first five prime collision tests: {sets_requiring_check} sets.")
    print(f"Of their {pairing_checks} pairings, all certified over at least one larger prime.")


if __name__ == "__main__":
    main()
