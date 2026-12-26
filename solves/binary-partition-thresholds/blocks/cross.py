from first import first
if not __debug__:raise SystemExit("Keep assertions on")
for c in [11,23,47,95,191,383,335,671,521,545,1295,10271,25,8737,207,415]:
 print(c,[first(c,i) for i in (6,7,8,9)],flush=True)
K=2450
a=[1]+[0]*K;ct=0
for c in range(1,401):
 for j in range(K.bit_length()):
    k=1<<j
    for i in range(k,K+1):a[i]=(a[i]+a[i-k])%512
 for e in range(1,10):
    n=1<<e
    for r in [0,1,n//2] if c<=30 else [0]:
        v=next((i for i,x in enumerate(a) if x%n==r),None)
        f=first(c,e,r)
        assert (f if f!=None and f<=K else None)==v,(c,e,r,v,f)
        ct+=1
print(ct,"comparison checks through",K,flush=True)
