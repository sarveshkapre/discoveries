# An exception to Sun’s proposed quadratic bound

[OEIS A248035](https://oeis.org/A248035) asks about the least positive m for which m+n divides φ(m)²+φ(n)². The claim here is the strict lower and weak upper bound

    232568920516 = 482254² < a(482254) ≤ 7657568896948.

The [note](bound.pdf) explains each part of the coverage. The upper bound has a short integer certificate. The lower bound depends on a finite computation. The first exception after 33, the exact minimum for 482254 and general existence are all outside the claim.

## Reproduce the computation

Use Python 3.10 or newer, python-flint 0.9.0 and a C++17 compiler with 128-bit integer support. From this directory run

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python reproduce.py
.venv/bin/python reproduce.py --full
```

The first command using the script checks a prime obstruction, a witness above the bound, integer sizes, both engines on four controls, and two tables of auxiliary witnesses. The full command compiles the C++ source in a temporary directory and reruns both exhaustive engines. Allow tens of minutes on a laptop. The program checks completion messages and raises on incomplete output or a witness. Keep Python assertions enabled. No saved output is read by the verification programs.

For n = 33 both engines must finish without finding a bounded witness. At 35, 37 and 167 each engine finds a witness that the driver verifies independently. The auxiliary compressed tables certify existence of bounded witnesses at 1 through 100000 except 33 and at 5731 of 5732 safe primes or their doubles from 100001 through 1000000. They do not enter the proof of the lower bound.

## Formal scope

The optional `repeated` directory contains a separate partial Lean development. It handles repeated prime factors above 10000, gives the cofactor identity, excludes prime and prime-square witnesses at any size, and checks the large explicit witness. It leaves the general smooth and single-occurrence cases to computation. It cannot certify the main result by itself.

In a Lake project with Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, set REPEATED to the absolute path of the repeated directory and run

```sh
export REPEATED
lake env sh -c 'cd "$REPEATED" && sh replay.sh'
```

The generated Lean files include all 2325 cofactor cases. The [fresh replay](../audit/totient-lean.log) checked all 37 ranges, one overlapping pilot and the combined theorem. The pilot is not an input to the combined proof. The saved logs in that directory are historical checks of the original dependency setup. The standalone copy defines the conjecture explicitly to remove an external statement import.
