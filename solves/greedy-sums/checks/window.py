"""Compare a direct scan by forbidden values with the inverse recursion and the block identity."""
def check(d,N):
    assert d>0 and N>4*d
    # Direct specification. Outcomes at each step are scalar Python integers.
    a=[0]
    holes=set()
    for i in range(1,N+2*d+1):
        x=a[i-1]+1
        while x in holes: x+=1
        a.append(x)
        if i>d:
            holes.add(x+a[i-d])
    # Independent construction with no table of holes.
    h=[0]
    for i in range(1,len(a)):
        j=h[-1]+1
        h.append(j if j+d<i and j+d+h[j]+h[j+d]<i else j-1)
    assert a==[i+y for i,y in enumerate(h)]
    s=[0]
    for i,y in enumerate(h[1:],1):
        s.append(s[-1]+y)
        assert 0 <= (3*i-1)//2 - a[i] <= d//2
    assert (3*(d+1)-1)//2-a[d+1]==d//2
    win=[s[i+2*d]-s[i]-d*i for i in range(N+1)]
    c=d*(d-1)//2
    assert c//2<=win[0]<=c
    assert win[0] < d+2*sum(t//3 for t in range(d))
    for i in range(N+1):
        assert c-win[0]<=win[i]<=win[0]
        assert win[i]>=c-win[h[i]]
        if h[i+2*d]>=d: assert win[i]<=c-win[h[i+2*d]-d]
        elif i: assert win[i]<win[i-1]
    D=[a[i]+a[i+d]-3*i for i in range(1,N+1)]
    assert min(D)>=(d-1)//2 and max(D)==d-1
    return (d,N,min(D),max(D),min(win),max(win))
if __name__=="__main__":
    count=0
    for d in [*range(1,257),511,512,513,1024,4096,10000]:
        record=check(d,max(2000,12*d))
        count+=record[1]
        if d in (1,2,3,4,8,16,32,36,40,64,256,512,4096,10000):print(*record)
    print('PASS',count,'indexed pairs checked')
