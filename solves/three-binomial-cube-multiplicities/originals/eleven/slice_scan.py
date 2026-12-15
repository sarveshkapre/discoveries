"""Run either fixed-ratio projection, or the algebraic endpoint check."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import gcd
from pathlib import Path

from replay import gp, read_sources

ROOT = Path(__file__).resolve().parent.parent
COLLISIONS = {1,2,3,Fraction(3,2)}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height",type=int)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--independent",action="store_true")
    mode.add_argument("--complex",action="store_true")
    opts=parser.parse_args()
    if opts.independent:
        source=read_sources("eliminants.gp","quadratic.gp")
        checker="qslice"
    else:
        source=read_sources("eliminants.gp")
        source+='\narm(a,b)=vector(4,j,3*a+(j-1)*(b-a));\nW=varhigher("W",Z);\n'
        source+=(ROOT/"five/support.gp").read_text()+(ROOT/"five/templates.gp").read_text()
        source+=read_sources("slices.gp")
        checker="slice"
        if opts.complex:
            source+=read_sources("complex.gp")
            checker="complexslice"
    ratios=(Fraction(sign*n,q) for n in range(1,opts.height+1)
            for q in range(1,n+1) if gcd(n,q)==1 for sign in (1,-1))
    def check(ratio):
        output=gp(source+f'\niferr(print({checker}({ratio})),e,print(e);quit(1));').strip()
        return f"{ratio} {output}"
    with ThreadPoolExecutor(3) as pool:
        for result in pool.map(check,(r for r in ratios if r not in COLLISIONS)):
            print(result,flush=True)

if __name__=="__main__":
    main()
