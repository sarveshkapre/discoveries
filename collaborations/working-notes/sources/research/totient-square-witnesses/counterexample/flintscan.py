from flint import fmpz
from math import gcd
from sys import argv
n=482254
fn=241126
start,end=map(int,argv[1:])
for t in range(start,end+1):
    g=gcd(n,t)
    l=t//g
    n0=n//g
    ft=int(fmpz(t).euler_phi())
    x,y=l*fn,ft*(n0+l)
    c=x*x+y*y
    while (v:=gcd(c,l))>1:
        c//=v
    divs=[1]
    lim=(n*n+n)//g
    for a,e in fmpz(c).factor():
        a=int(a);old=divs[:]
        for j in range(1,e+1):
            aj=a**j
            divs.extend(i*aj for i in old if i<=lim//aj)
    for d in divs:
        if d<=n0 or (d-n0)%l:continue
        q=(d-n0)//l
        if q<2 or t%q==0 or not fmpz(q).is_prime():continue
        m=t*q
        if m<=n*n and (fn*fn+(ft*(q-1))**2)%(n+m)==0:
            print(n,m,t,q,flush=True)
            raise SystemExit
    if t%50000==0: print('checked through',t,flush=True)
