"""Build the finite part of the shrinking-array certificate, Python 3.9+."""
from pathlib import Path
import sys
import certificate as c

def main():
    L=int(sys.argv[1])
    if not (300000 <= L <= 90000000 and L%30==0):
        raise ValueError("Use a multiple of 30 in [300000,90000000].")
    c.LOG_SCALE=L
    low,high=c.log_interval(2,1)
    B=L*low//c.LOG_PRECISION
    if not B*c.LOG_PRECISION < low*L <= high*L < (B+1)*c.LOG_PRECISION:
        raise ValueError("Unresolved log threshold.")
    primes=c.primes_through(10000)
    with Path(sys.argv[2]).open("w",encoding="ascii") as out:
        print(L,B,c.WEIGHT,len(primes),file=out)
        for p in primes:
            print(p,file=out)
            for law in c.prime_weights(p):
                print(len(law),*(x for z in sorted(law.items()) for x in z),file=out)

if __name__=="__main__":
    main()
