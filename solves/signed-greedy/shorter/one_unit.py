"""Nonstandard seed experiment. This is NOT a counterexample to Thanh 1.20."""
from itertools import count
C=(-9,9,5,-1,-3)
assert sum(C)==1

def greedy(start):
    a=list(start)
    F=set()
    A=set(a)
    while True:
        x=a[-1]+1
        while True:
            p,q,r,s=a[-4:]
            v=-9*p+9*q+5*r-s-3*x
            if x not in F and x!=v and v not in A:break
            x+=1
        a.append(x)
        F.add(v);A.add(x)
        yield a,A,F,v

def main():
    regular=greedy([0,1,2,3])
    for j in range(4,10000):
        a,A,F,v=next(regular)
        assert a[j]==3*(j//2)+j%2
    gen=greedy([0,1,2,4])
    for j in range(4,118):
        a,A,F,v=next(gen)
    assert a[-4:]==[216,217,220,230] and max(F)==221
    assert 186 not in A and 209 not in A
    X,G=230,10
    def take(x,y):
        b,_,_,v=next(gen)
        assert b[-1]==x and v==y,(len(b)-1,x,b[-1],y,v)
    for k in range(9):
        assert X-5*G+6 not in A and X-3*G+9 not in A
        assert max(F)<=X
        assert a[-4:]==[X-G-4,X-G-3,X-G,X]
        for j,v in zip((1,2,3,6,7,9,10,12),(-5*G+6,20,9*G-6,-2,-3,5,23,8)):
            take(X+j,X+v)
        Z=X+9*G-9
        for r in range(X+12,Z,3):
            take(r+1,r+5);take(r+3,r-1)
        take(Z+1,Z+5)
        take(Z+4,Z-4)
        take(X+12*G-7,X+4)
        X,G=X+12*G-7,3*G-2
        print(k+1, len(a)-1,X,G)
if __name__=='__main__':main()
