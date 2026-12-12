# Five preimages of one divisor sum

Read [the two-page proof](five.pdf) or compile [the source](five.tex). Run `python3 verify.py` with standard Python and assertions enabled. The verifier checks the five prime pairs, the factorization of the fixed divisor sums and two example groups of five inputs. It needs no network, third-party packages or saved results.

The density bound uses [Theorem 6, page 7](https://arxiv.org/pdf/1906.05927#page=7). The printed hypothesis allows a and c at least one. Set a = b = 1 and c = 2. The proof counts distinct divisor sums up to X. The constant implicit in the lower bound can be small. No estimate at a specified finite X is claimed.

## What changes from the earlier draft

The earlier construction chose between two different multipliers, one for a prime cofactor and another for a product of two primes. Here the same five multipliers work together in both cases. Changing the square from 2² to 23² contributes the missing factor 79 to the common divisor sum. This also separates the two sets of outputs. No maximality claim is made for five.

The search programs are exploratory. Run `python3 profiles.py` for exponent patterns, `python3 search.py` for the first collision search, then `python3 maximize.py 2 1800` with python-flint 0.9.0 for the five pairs. The proof uses the resulting fixed pairs and a separate analytic argument. It does not require an exhaustive search over possible constructions.
