"""Generate kernel-checkable certificates for m=s*q^2 in a cofactor interval."""
import argparse
from math import gcd
from pathlib import Path

from flint import fmpz


def factorization(n):
    return [(int(p), e) for p, e in fmpz(n).factor()]


def lean_list(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def emit_prime(p, known, lines):
    if p in known:
        return
    if p < 1_000_000:
        lines.append(f'private theorem prime{p} : Nat.Prime {p} := by norm_num')
    else:
        factors = factorization(p - 1)
        for r, _ in factors:
            emit_prime(r, known, lines)
        a = 2
        while any(pow(a, (p - 1) // r, p) == 1 for r, _ in factors):
            a += 1
        expanded = [r for r, e in factors for _ in range(e)]
        names = ', '.join(f'prime{r}' for r, _ in factors)
        lines.extend([
            f'private theorem prime{p} : Nat.Prime {p} := by',
            f'  apply Numerals.prime_of_lucas_residues _ {a} {lean_list(expanded)}',
            '  · decide', f'  · simp [{names}]', '  · decide +kernel', '  · simp <;> decide +kernel',
        ])
    known.add(p)


def generate(start, end):
    n = 482254
    ns = f'TotientCounterexample.RepeatedRange_{start}_{end}'
    lines = ['import Repeated', f'namespace {ns}', 'set_option maxRecDepth 20000',
             'set_option maxHeartbeats 0']
    known = set()
    for s in range(start, end + 1):
        f = int(fmpz(s).euler_phi())
        g = gcd(s, n)
        u, v = s // g, n // g
        a = f*f*v*(v-u) + (u*241126)**2
        b = 2*u*v*f*f
        full = u*a*a + v*b*b
        reduced = full
        while (d := gcd(reduced, u)) > 1:
            reduced //= d
        removed = full // reduced
        e = 0
        while pow(u, e, removed) != 0:
            e += 1
        factors = factorization(reduced)
        for p, _ in factors:
            emit_prime(p, known, lines)
        powers = lean_list(f'({p}, {k})' for p, k in factors)
        names = ', '.join(f'prime{p}' for p, _ in factors)
        lines.extend([
            f'private theorem row{s} : ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness ({s}*q^2) := by',
            f'  apply repeatCertificate {s} {g} {u} {v} {f} {removed} {e} {powers}',
            '    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)',
            '    (by decide +kernel) (by decide +kernel) (by decide +kernel)',
            f'  · simp [{names}]', '  · decide +kernel',
        ])
    theorem = f'range{start}_{end}'
    lines.extend([f'theorem {theorem} (s : ℕ) (lo : {start} ≤ s) (hi : s ≤ {end}) :',
                  '    ∀ q : ℕ, q.Prime → 10000 < q → ¬Witness (s*q^2) := by',
                  '  interval_cases s'])
    lines.extend(f'  · exact row{s}' for s in range(start, end + 1))
    lines.extend([f'end {ns}', f'#print axioms {ns}.{theorem}'])
    return '\n'.join(lines) + '\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('start', type=int)
    parser.add_argument('end', type=int)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if not 1 <= args.start <= args.end <= 2325:
        parser.error('the complete cofactor interval is 1 through 2325')
    args.output.write_text(generate(args.start, args.end))
