"""Rebuild and check the eighth-term trees. Run with python3 -I -B replay.py."""
from concurrent.futures import ThreadPoolExecutor
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import region
import data8 as data
from seventh import admission


def compile_program(path):
    subprocess.run([os.environ.get("CXX","c++"),"-std=c++20","-O3",
                    str(HERE/"produce.cpp"),"-o",str(path)],check=True)


def produce(path,mode,row,n=1):
    source=(" ".join(map(str,row))+"\n").encode("ascii")
    result=subprocess.run([path,mode],input=source,env=dict(os.environ,START=str(n)),
                          stdout=subprocess.PIPE,check=True)
    return result.stdout


def check_upper(r):
    # Test all n >= 1, even if the minimality proof starts later.
    h=(600+r,600)
    rows=[[(a+b,a) for a,b in row] for row in data.affine_rows(r)]
    weights=[[1]]
    for row in rows[1:-1]:
        weights.append(admission.dot(row,weights))
        assert min(weights[-1])>0
    digits=rows[-1]
    assert all(a>=0 and b>=0 for a,b in digits)
    a,b=digits[-1]
    assert a>1 and 3*a>h[0] and 3*b>=h[1]
    for s in (1,2):
        admission.admissible(h,rows[:-1],digits,weights,s)


def tail(path,r,n):
    check_upper(r)
    rows=data.affine_rows(r)
    row=[r]+[v for digits in rows for pair in digits for v in pair]
    tree=produce(path,"tail",row,n)
    return region.verify(BytesIO(tree),(600,r),rows,n,r,True)


def constant_rows(w):
    result=[]
    for i,x in enumerate(w):
        row=[]
        for y in reversed(w[:i]):
            a,x=divmod(x,y)
            row.append((0,a))
        assert x==(1 if not i else 0)
        result.append(tuple(reversed(row)))
    return tuple(result)


def finite(path,h,exceptions):
    w=data.terms(h,exceptions)
    assert w[-1]>w[-2] and not admission.forbidden(w[:-1],h,w[-1])
    rows=constant_rows(w)
    tree=produce(path,"finite",(h,*w))
    return region.verify(BytesIO(tree),(0,h),rows,0,h,False)


def total(name,stream):
    all_counts=[0]*5
    for i,row in enumerate(stream,1):
        all_counts=[x+y for x,y in zip(all_counts,row,strict=True)]
        if i%100==0:
            print(name,i,"passed",flush=True)
    print(name,i,"boxes, splits, witnesses, contradictions, parity",*all_counts,flush=True)
    return all_counts


def run(path,mode):
    starts=data.starts()
    workers=max(1,min(8,int(os.environ.get("JOBS","3"))))
    with ThreadPoolExecutor(workers) as pool:
        if mode!="finite":
            a=total("progressions",pool.map(lambda r:tail(path,r,starts[r]),range(600)))
        if mode!="tail":
            exc=data.corrections()
            seq=data.finite_orders()
            assert set(exc)<=set(seq)
            b=total("individual",pool.map(lambda h:finite(path,h,exc),seq))


if __name__=="__main__":
    mode=sys.argv[1] if len(sys.argv)>1 else "both"
    assert mode in ("tail","finite","both")
    with TemporaryDirectory() as tmp:
        binary=Path(tmp)/"produce"
        compile_program(binary)
        run(binary,mode)
