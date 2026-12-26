from independent import paths,deal,coeff,edges
from pathlib import Path
import sys,zipfile
sys.path.insert(0,'.')
from c7 import next_share
def compare():
    seen={}
    count=0
    for p in paths():
        h=();X=()
        for i,share in enumerate(deal(p)):
            h+=sum(1<<a for a,b in edges(p) if b==i),
            row=next_share(h,X)
            assert row==tuple(tuple(coeff(y)) for y in share),(h,i)
            assert seen.setdefault(h,row)==row
            X+=row,
            count+=7*53
    assert len(seen)==913
    print(count,'coefficient matches across 720 orientations, including repeated histories')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not optimize')
    compare()
