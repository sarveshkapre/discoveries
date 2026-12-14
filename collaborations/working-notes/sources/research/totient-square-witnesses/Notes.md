# A248035 — sums of two squared totients

For every positive n, Sun asks for a positive m such that m+n divides φ(m)²+φ(n)². There should be a witness with m ≤ n² except when n=33. The upstream R1 already proves the exceptional case and treats small n. [Statement](https://lefttosolve.com/p/oeis-a248035) · [OEIS reference table](https://oeis.org/A248035/b248035.txt)

## Composite inputs

Taking m=n works exactly when n divides φ(n)². This is equivalent to requiring every prime factor of n to divide φ(n). For p occurring with exponent k≥2 in n, φ(pᵏ)=pᵏ⁻¹(p−1) divides φ(n), and 2(k−1)≥k. Primes of exponent one are handled by the prime-support condition. The converse follows from primality.

Consequently, the remaining composites admit a factorization n=pt with p prime, t>1, p∤t and p∤φ(t). The reduction gives a direct Lean proof of this implication and uses the diagonal witness in all other cases. This includes all powerful numbers, for which every prime divisor appears at least twice. Between 34 and 100,000 inclusive, exactly 974 composites admit the diagonal witness. The official checker accepted the reduction and the proof of the prime-support criterion. The residual case and the parent prime case remain open.

## Counterexample search

A totient sieve searched m in increasing order for each n from 1 through 100,000. The first pass stopped at one million. A segmented sieve handled the 267 remaining inputs. Only n=56,614 survived to one billion. Its first witness was m=1,663,331,454, about 51.9% of n². The results agree with all 10,000 published OEIS entries. A separate trial-factorization program verified every recorded divisibility and size bound. The upstream proof establishes why no smaller bounded witness exists for the exception n=33.

The compressed table stores one row per input. Running `python3 verify.py` from this directory verifies the witnesses. The C++ sources preserve the two increasing searches. To reproduce the full range, compile each with a C++17 compiler, then run the first executable with `1 100000 1000000 first.txt` and the second with `first.txt 3205144996 extra.txt`. Keep every positive result from the first pass and replace each zero with the result from the second pass.

The largest misses in the initial pass clustered at safe primes p=2q+1 and their doubles, where φ(p)=φ(2p)=2q. For additional inputs in these families, a different search tries m=tℓ with ℓ prime and ℓ∤t. The divisor d=n+tℓ must divide t²φ(n)²+φ(t)²(n+t)². This follows by multiplying the original divisibility by t² and substituting tℓ≡−n modulo d. Each divisor d yields at most one candidate ℓ. Direct substitution checks every candidate, including when t shares factors with d.

## Computational counterexample to the quadratic bound

Set n=482254=2·241127. Its totient is 241126. The complete search found no witness among 1 through 232568920516=n². It found the larger witness 7657568896948=4·8563·223565599. Its totient is 3828337300152. Dividing the sum of the two squared totients by 7657568896948+482254 gives exactly 1913944981490. This settles the unbounded existence question for this input. The least witness for this input and the smallest counterexample above 100000 have not been determined.

Of the 5,732 safe primes p=2q+1 and doubles 2p between 100001 and 1000000 inclusive, the remaining 5,731 all have verified bounded witnesses in the second compressed table. These witnesses need not be the least.

The native full-range check separates m by its prime factors. The first executable enumerates all 10000-smooth values in the range including 1. The second tests all pairs with a prime factor q>10000 and cofactor t>1000000 and separately handles repeated q at all cofactor sizes. A prime with cofactor above 1000000 is necessarily below 482254. For a single-occurrence prime with smaller cofactor, the Python program factors the necessary integer described above and enumerates its divisors. For this first check an integer quotient, when it exists, is recovered exactly by rounding a binary64 division: each integer operand is exactly representable, the quotient is below 2⁴⁰, and the rounding error at the multiply-add and division together is below 0.001. Candidate equalities are tested again in unsigned 128-bit integers.

The second check uses full 128-bit integer remainders. For the portion with largest prime at most n it calculates totients independently from smallest prime factors or from a descending prime-power enumeration. For a prime q>n, the cofactor t cannot exceed n and q cannot divide t. The Python half factors the full cofactor integer without cancellation, verifies the product and the primality of its factors, and enumerates divisors in the allowed interval. It found no prime candidate across the 482254 cofactor values. Both halves reproduced the known exclusion at 33 and found witnesses on controls 35, 37 and 167.

In the counterexample folder, compile `check_small_prime_factors.cpp` with a C++17 compiler and `-O3`, then run the executable with arguments `482254 12000`. Run `check_large_prime_factor.py 482254` with python-flint installed. For the first search run the smooth executable with argument `10000`, the middle executable without arguments, and `flintscan.py 1 1000000`.

Lean checked the covering implication, the cofactor divisibility identity, the above-bound witness, and the exclusions of all primes and all prime squares, even above the bound. The prime-square proof eliminates the prime variable and checks divisors of 84512860953559385447300. The native exhaustive exclusion still requires a Lean certificate to close the original statement. The two officially accepted files in the parent folder concern the earlier diagonal reduction, separately from this computational disproof.

The reusable Lean certificate now excludes every m=tq with 1≤t≤32, q prime and q∤t, without an upper limit on q. It factors the cofactor integer, verifies primality of its factors with Lucas certificates when needed, and checks every divisor. A second coverage theorem matches the independent split at q=n. For q>n a putative bounded witness has t≤n and q∤t. The remaining kernel obligations are the full small-prime-factor exclusion and the large-prime cofactor checks beyond the certified prefix.

The independent exact replay finished both halves on 2026-12-09 UTC with no bounded witness. Its small-factor branch checked 19,591,896,979 values containing only primes up to 12000 before scanning the additional prime factors up to 482254. The final lines of the two replay logs record completion on either side of 482254. Together the checks give 232568920516 < a(482254) ≤ 7657568896948.

For a repeated prime q>10000, writing m=s*q² bounds s by 2325. Eliminating q from the divisibility condition gives a fixed integer for each s. Removing factors known to be coprime to the possible divisor leaves 173568 positive divisors across all 2325 cases. The Lean certificate generator checks the arithmetic, certifies the prime factors and tests the divisors. Its first ranges passed the kernel. The complete repeated-prime class is being assembled independently of the remaining smooth and single-prime-factor obligations.
