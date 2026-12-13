"""Generate the exception-free classification for all N > 255
whose least prime factor is at least 29. Standard Python 3.9+.

Every variable is an integer row in the current free parameters.
Each permitted pivot is a unit modulo all N under consideration.
The output gives one anchor per internal branching node, preorder.
Run with no arguments and compare standard output to anchors.txt.
"""
from collections import Counter
from functools import lru_cache
from math import gcd
import sys

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sym(a):return a if a>=neg(a) else neg(a)

def cross(B):
    A0,A1,A2,B1,B2,h=B
    zero=tuple(0 for _ in A0)
    A=(A0,A1,A2);U=(zero,B1,B2)
    # Keys are unoriented exponents for C(a) = X^a + X^(-a).
    T=Counter()
    def plus(d,e,r,f):
        # f*(t^d-t^-d)(t^e-t^-e)(t^r+t^-r), with r=0 used for one term
        for k in ([r,neg(r)] if any(r) else [r]):
            T[sym(add(add(d,e),k))]+=f
            T[sym(add(sub(d,e),k))]-=f
    for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
        d=sub(A[i],U[i])
        plus(d,sub(A[j],A[k]),zero,4)
        plus(d,sub(A[j],U[k]),h,-2)
        plus(d,sub(U[j],A[k]),h,-2)
        plus(d,sub(U[j],U[k]),zero,2)
        plus(d,sub(U[j],U[k]),add(h,h),1)
    return {a:b for a,b in T.items() if b}

def excluded(B):
    A0,A1,A2,B1,B2,h=B
    zero=tuple(0 for _ in h)
    A=(A0,A1,A2);U=(zero,B1,B2)
    if not any(h):return 'h'
    if len(set(A))<3 or len(set(U))<3:return 'endpoints'
    if any(sym(sub(a,b))==sym(h) for a,b in zip(A,U)):return 'side'
    if sum(a==b for a,b in zip(A,U))>=2:return 'axes'
    for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
        if A[i]==U[i] and add(A[j],A[k])==add(U[j],U[k])==add(A[i],A[i]):return 'mirror'
    return ''

stats=Counter()

@lru_cache(None)
def unit(a):
    if not a:return False
    for i in (2,3,5,7,11,13,17,19,23):
        while a%i==0:a//=i
    return a==1

def pivot(eq):
    return min(((abs(x),i) for i,x in enumerate(eq) if unit(abs(x))),default=None)

def reduce(B,eq):
    if not any(eq):return B
    if pivot(eq) is None:raise ValueError(("unusable pivot",eq))
    v=pivot(eq)[1]
    # Parameter i different from v is replaced by d times a new parameter.
    d=eq[v]
    return tuple(tuple(d*x-a[v]*y for i,(x,y) in enumerate(zip(a,eq)) if i!=v) for a in B)

def count(B):
    reason=excluded(B)
    if reason:
        stats[reason]+=1
        return
    n=len(B[0])
    stats['dimension '+str(n)]+=1
    T=cross(B)
    if not T:raise ValueError(("undecided",B))
    if n==1:
        # The coefficient of h times the last parameter is 1 modulo N.
        # Consequently both the parameter and the common factor are units.
        z=gcd(*(a[0] for a in B))
        if not z or any(a[0]%z for a in T):raise ValueError(("content",B))
        C={a[0]//z:m for a,m in T.items()}
        width=min(max(a+b for b,l in C.items() if l*m<0) for a,m in C.items())
        stats['maximum width']=max(stats['maximum width'],width)
        if width>255:raise ValueError(("increase finite range",B,width))
        return
    # Any nonzero coefficient requires a coincident coefficient of the opposite sign.
    opts=None
    for a,m in sorted(T.items(),key=lambda t:-abs(t[1])):
        choices={sym(e) for b,v in T.items() if m*v<0 for e in (sub(a,b),add(a,b))}
        if all(pivot(e) for e in choices) and (opts is None or len(opts)>len(choices)):
            opts=choices
            anchor=a
    if not opts:raise ValueError(("no anchor",B))
    print(*anchor)
    for e in sorted(opts):count(reduce(B,e))

def match(s):
    if not s:
        yield []
    else:
        for i in range(1,len(s)):
            for op in (add,sub):
                for m in match(s[1:i]+s[i+1:]):
                    yield [op(s[0],s[i])]+m

def reduceeq(B,e):
    return tuple(sum(x*a for x,a in zip(e,col)) for col in zip(*B))

def main():
    E=tuple(tuple(int(i==j) for j in range(6)) for i in range(6))
    A0,A1,A2,U1,U2,h=E
    A=E[:3];U=(sub(A0,A0),U1,U2)
    forms=[]
    for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
        d=sub(A[i],U[i]);e=sub(U[j],U[k])
        forms.extend([add(d,e),sub(d,e)])
    for eqs in match(forms):
        stats["signed matchings"]+=1
        B=E
        for e in eqs:
            B=reduce(B,reduceeq(B,e))
        count(B)
    for key in sorted(stats):print(key,stats[key],file=sys.stderr)

if __name__=='__main__':main()
