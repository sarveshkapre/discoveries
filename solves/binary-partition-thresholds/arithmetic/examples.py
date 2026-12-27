"""Independent multiplication of truncated ordinary series, no section operators."""
from math import comb
def row(c,limit):
    width = 40
    assert (limit+1)*511**2 < 1<<width
    f=[1]
    for n in range(1,limit+1):
        f.append((f[-1]+(0 if n%2 else f[n//2]))%512)
    stride=1<<width
    mask=511*(stride**(limit+1)-1)//(stride-1)
    g=int.from_bytes(b''.join(x.to_bytes(5,'little') for x in f),'little')
    z=1
    while c:
        if c%2:z=(z*g)&mask
        c//=2
        if c:g=(g*g)&mask
    raw=z.to_bytes(5*(limit+1),'little')
    return [int.from_bytes(raw[i:i+2],'little') for i in range(0,len(raw),5)]
def exact(c,limit):
    # Add the multiplicities of one part size in one color at a time.
    t=[1]+[0]*limit
    for _ in range(c):
        k=1
        while k<=limit:
            for i in range(k,limit+1):t[i]+=t[i-k]
            k*=2
    return t
def first(a,m):
    return next((n for n,v in enumerate(a) if v%m==0),None)
def val(x):
    assert x!=0
    return (x&-x).bit_length()-1
t=exact(11,12)
assert (t[2],t[6],t[12])==(77,24508,11599632)
assert exact(2,14)[-1]==576
for c,n in enumerate([None,14,None,5,10,9,None,9,32,3,None,13,10,15,None,17,4,19,40,21,38],1):
    a=exact(c,40)
    assert row(c,40)==[v%512 for v in a]
    assert first(a,32)==n
for n,y in enumerate(row(11,4096)):
    q,d=divmod(n,16)
    w=1+val(q)%2 if q else 0
    assert val(y)==[w,w+2,w,4][d//4]
p=[1]
for k,r in [(1,21),(2,5),(4,5),(8,5)]:
    for _ in range(r):
        p=[x-y for x,y in zip(p+[0]*k,[0]*k+p)]
a=[1,-1,2,-2,-3,3]
for i,u in enumerate([1,3,5,7,12,20,28,4,5,7,1,3,16,16,16,16]):
    m=32 if i%8>=4 else 8
    b=a if i<12 else [1,0,0,0,1,0]
    assert all((x-u*y)%m==0 for x,y in zip((p+[0]*5)[i::16],b))
print('21 small-color rows, 4097 eleven-color terms and all 16 polynomial sections agree.')
for c,checks in [(39,{32:None}),(71,{32:16}),(1035,{32:1036,64:2060}),(137,{32:274,64:None}),(2185,{32:274,64:2322}),(47,{64:52,128:None,256:None}),(95,{64:104,128:104,256:None}),(191,{64:208,128:208,256:208}),(10271,{128:4112,256:None}),(8737,{256:17476,512:None})]:
    N=max([4096]+[x for x in checks.values() if x])
    a=row(c,N)
    for m,n in checks.items():
        f=first(a,m)
        if (c,m) in ((2185,64),(8737,256)):assert a[n]%m==0
        else:assert f==n,(c,m,f,n)
    print(c,'first within',N,[(m,first(a,m)) for m in checks],flush=True)
    if c==137:assert [a[n]%64 for n in [0,2,18,274]]==[1,54,40,32]
# Try every applicable base below 129 at all seven precisions, plus two deliberately invalid hypotheses.
rows={c:row(c,512) for c in range(1,256)}
total=0
for e in range(3,10):
    m=2**e
    for x in range(2,129):
        if x%(m//4):continue
        for n in range(512):
            assert (rows[2*x-1][n]%m==0)==(rows[x-1][n//2]%m==0)
            total+=1
assert rows[47][52]%128 and rows[95][104]%128==0
assert rows[95][104]%256 and rows[191][208]%256==0
print(total,'individual doubling comparisons plus two failures outside the hypotheses')
