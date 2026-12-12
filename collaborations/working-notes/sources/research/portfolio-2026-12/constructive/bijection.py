"""Rank, unrank and translate the original Class 110 avoidance classes.

All counts use exact integers. No list of the members of a class is stored.
The approved preprint proves the enumeration behind this follow-up algorithm.
"""
from math import comb
from itertools import product,combinations
from random import Random


def conv(a,b,k):
    return sum(a[i]*b[k-i] for i in range(k+1))


class Class110:
    def __init__(self,n):
        if n<0:raise ValueError("negative length")
        self.n=n
        self.size=comb(2*n-2,n-1) if n else 1
        self.start={'left':(0,(2,),True),'right':(0,True)}
        if not n:return
        width=n+1
        A,B,C,D,P,Q,R=([[0]*n for _ in range(width+1)] for _ in range(7))
        self.A,self.B,self.C,self.D,self.P,self.Q,self.R=A,B,C,D,P,Q,R
        for g in range(1,width+1):
            A[g][0]=C[g][0]=P[g][0]=Q[g][0]=R[g][0]=1
        for k in range(1,n):
            j=k-1
            for g in range(1,width-k+1):
                B[g][k]=A[g][j]+B[g][j]
                D[g][k]=C[g+1][j]+D[g+1][j]
                for d in range(1,g):
                    h=g-d
                    A[g][k]+=conv(A[d],A[h],j)
                    B[g][k]+=conv(A[h],B[d],j)+B[h][j]
                    C[g][k]+=conv(C[h+1],A[d],j)
                    D[g][k]+=conv(C[h+1],B[d],j)+D[h+1][j]
                P[g][k]=sum(P[i][j] for i in range(2,g+2))
                Q[g][k]=P[g][j]+sum(Q[i][j] for i in range(2,g+2))
                R[g][k]=R[g+1][j]+sum(Q[i][j] for i in range(2,g+2))
        assert C[2][n-1]+D[2][n-1]==R[1][n-1]==self.size

    def bounded(self,F,g,k):
        return [conv(self.A[g],F,j)+self.B[g][j] for j in range(k+1)]

    def left_blocks(self,state,pos,k):
        lo,gaps,growing=state
        F=[1]+[0]*k
        x=lo
        for i,g in enumerate(gaps):
            last=growing and i==len(gaps)-1
            L,H=(self.C,self.D) if last else (self.A,self.B)
            # Seen choice drops all preceding gaps.
            w=g+int(last)
            yield x,(x,(w,),last),L[w][k]+H[w][k]
            for d in range(1,g):
                # Unseen choice first appends a bounded width d to the prefix.
                G=self.bounded(F,d,k)
                v=w-d
                yield x+d,(lo,gaps[:i]+(d,v),last),conv(L[v],G,k)+H[v][k]
            F=self.bounded(F,g,k)
            x+=g

    def right_blocks(self,state,pos,k):
        # lo=0 denotes the all-zero prefix. Otherwise lo is the least
        # permitted positive value. pos is the current prefix length.
        lo,available=state
        if not lo:
            yield 0,state,self.R[pos+1][k]
        elif available:
            yield 0,(lo+1,False),self.P[pos-lo+1][k]
        row=self.Q if available else self.P
        for x in range(max(lo,1),pos+1):
            yield x,(x,available),row[pos+2-x][k]

    def walk(self,side,word=None,index=None):
        if side not in self.start:raise ValueError("unknown side")
        if (word is None)==(index is None):raise ValueError("provide a word or a rank")
        ranking=word is not None
        if ranking:
            if len(word)!=self.n or (self.n and word[0]!=0):raise ValueError("invalid word")
            index=0
        elif not 0<=index<self.size:raise ValueError("rank outside class")
        if not self.n:return 0 if ranking else ()
        state=self.start[side]
        blocks=self.left_blocks if side=='left' else self.right_blocks
        out=[0]
        for i in range(1,self.n):
            for x,child,w in blocks(state,i,self.n-i-1):
                if ranking:
                    if word[i]==x:break
                    index+=w
                elif index<w:break
                else:index-=w
            else:raise ValueError("forbidden or out-of-range entry")
            state=child
            out.append(x)
        if ranking:return index
        assert index==0
        return tuple(out)

    def rank(self,side,word):
        return self.walk(side,word=word)

    def unrank(self,side,i):
        return self.walk(side,index=i)

    def convert(self,side,word):
        return self.unrank('right' if side=='left' else 'left',self.rank(side,word))


def independent(word):
    pats=set()
    for t in combinations(word,3):
        ordered=sorted(set(t))
        pats.add(''.join(str(ordered.index(v)) for v in t))
    return pats.isdisjoint({'101','102','110'}),pats.isdisjoint({'021','100','101'})


def check():
    if not __debug__:raise RuntimeError("Use normal Python with assertions")
    count=0
    for n in range(9):
        codec=Class110(n)
        left,right=[],[]
        for word in product(*(range(i+1) for i in range(n))):
            l,r=independent(word)
            if l:left.append(word)
            if r:right.append(word)
        assert len(left)==len(right)==codec.size
        for j,(x,y) in enumerate(zip(left,right)):
            assert codec.rank('left',x)==codec.rank('right',y)==j
            assert codec.convert('left',x)==y and codec.convert('right',y)==x
            count+=1
        print('length',n,'exhaustive matched pairs',codec.size,flush=True)
        if n==5:
            for j,(x,y) in enumerate(zip(left,right)):
                if x!=y and len(set(x))>=3:
                    print('example',j,x,'->',y)
                    break
    print('total exhaustive pairs',count)
    rng=Random(110)
    for n in (12,24,48):
        codec=Class110(n)
        indices=[0,1,codec.size//2,codec.size-2,codec.size-1]
        indices.extend(rng.randrange(codec.size) for _ in range(15))
        for j in indices:
            x=codec.unrank('left',j);y=codec.unrank('right',j)
            assert independent(x)[0] and independent(y)[1]
            assert all(0<=a<=i and 0<=b<=i for i,(a,b) in enumerate(zip(x,y)))
            assert codec.rank('left',x)==j and codec.rank('right',y)==j
            assert codec.convert('left',x)==y and codec.convert('right',y)==x
        print('length',n,'class size',codec.size,'tested ranks',len(indices),flush=True)


if __name__=='__main__':check()
