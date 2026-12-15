"""Independent integer bitset proof for the height test, using only the saved masks.

Each bit indexes a possible denominator. Invert the forbidden residues
modulo p to translate the exclusion from ratios to denominator classes.
The final check is on all integer pairs, without reducing them in advance.
"""
import re
import sys
from math import gcd
from pathlib import Path

ALLOWED = {(-1,1),(-2,1),(-3,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),
           (-3,2),(3,2),(5,2),(4,3),(5,3),(6,5)}

def read_masks(f):
    table = {}
    for l in f.read_text().splitlines():
        m = re.fullmatch(r'(\d+) (\d+) (0x[a-f0-9]+)', l)
        if m:
            p, count, mask = int(m[1]), int(m[2]), int(m[3], 16)
            if (p in table or mask.bit_count()!=count or mask.bit_length()>p
                    or any(p%k==0 for k in range(2, p))):
                raise ValueError(l)
            table[p] = {j for j in range(p) if mask>>j & 1}
    if len(table) != 44:
        raise ValueError("table length")
    return sorted(table.items(), key=lambda x: -len(x[1])/x[0])

def make_band(p, forbidden, start, width):
    shifts = [pow(r, -1, p) for r in forbidden if r]
    cap = (1<<width)-1
    repeats = ((1<<((width+p-1)//p*p))-1) // ((1<<p)-1)
    # Bit 0 corresponds to q=start. A zero numerator residue removes
    # the units only if ratio zero is a certified exclusion.
    result = []
    for b in range(p):
        if b:
            deleted = sum(1<<((b*inv-start)%p) for inv in shifts)
        elif 0 in forbidden:
            deleted = ((1<<p)-1) ^ (1<<((-start)%p))
        else:
            deleted = 0
        result.append(cap ^ ((deleted*repeats)&cap))
    return p, result

def check(reference,H):
    if not 6 <= H <= 2000000:
        raise ValueError("height")
    rules = read_masks(reference)
    counts = dict.fromkeys(ALLOWED,0)
    visited = 0
    width = 131071
    split = 15
    for start in range(1,H+1,width):
        masks = [make_band(p,blocked,start,width) for p,blocked in rules[:split]]
        full = (1<<width)-1
        for magnitude in range(start,H+1):
            length = min(width,magnitude-start+1)
            visited += 2*length
            base = full if length == width else (1<<length)-1
            for n in (magnitude,-magnitude):
                candidates = base
                for p,keep in masks:
                    candidates &= keep[n%p]
                    if not candidates:
                        break
                while candidates:
                    bit = candidates.bit_length()-1
                    candidates ^= 1<<bit
                    q = start+bit
                    if any(q%p and n*pow(q,-1,p)%p in bad for p,bad in rules[split:]):
                        continue
                    g = gcd(magnitude,q)
                    # A key outside ALLOWED fails here.
                    counts[n//g,q//g] += 1
        print("last denominator",min(H,start+width-1),flush=True)
    if visited != H*(H+1) or any(k != H//abs(a) for (a,b),k in counts.items()):
        raise ValueError((visited,counts))
    print("integer masks:",visited,"pairs,",sum(counts.values()),"multiples")
    print(sorted(counts.items()))

if __name__ == "__main__":
    check(Path(sys.argv[1]),int(sys.argv[2]))
