"""Check the projected row inequality and the small residue examples."""
from fractions import Fraction
from itertools import permutations
from math import isqrt
from pathlib import Path
import subprocess

def require(condition):
    if not condition:
        raise ValueError('failed check')

def bound(r,m):
    d=r+m-1
    return isqrt(int(m*Fraction(m*m//4,m*(m-1))**(m-1) * d**d))

def rows():
    tested=0
    for m in range(2,121):
        for h in range(m+1):
            sq=h*(1-Fraction(h,m))**2+(m-h)*Fraction(h,m)**2
            require(sq==Fraction(h*(m-h),m))
            require(sq*Fraction(m*(m-1),m*m//4)<=m-1)
            tested+=1
    print('Projection identities and bounds:',tested)
    for r in range(4,10):
        n=2*r+5
        print(n,bound(r,5),isqrt(n**n)//2**(n-1))

def windows():
    count=0
    for p in [3,5,7]:
        for k in range(1,5):
            for word in permutations(range(1,p),k):
                if sum(word)%p==0:continue
                windows=[]
                for i in range(k):
                    x=0
                    run=[]
                    for z in word[i:]+word[:i]:
                        x=(x+z)%p
                        run.append(x)
                    windows.append(run)
                if any(len(set(r))<k for r in windows):continue
                for b in range(1,2**p-1):
                    V={i for i in range(p) if b>>i&1}
                    found=lambda xs:any(all((s+x)%p not in V for s in r) for s in xs for r in windows)
                    require(found(range(p))==found(V))
                    count+=1
    print('Admissible words and proper nonempty vertex sets:',count)

def streams():
    exe=lambda name:str(Path(name).resolve())
    g=subprocess.run([exe('exceptional_generator'),'17'],check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE).stdout
    require(g[:10]==b'E475SEQ1\x11\0' and len(g)>28 and g[14]>=10)
    run=lambda b:subprocess.run([exe('exceptional_verifier')],input=b,stdout=subprocess.PIPE,stderr=subprocess.PIPE).returncode
    require(run(g)==0)
    for b in [g[:1],g[:-1],g+b'\0',g[:8]+b'\x09'+g[9:],g[:10]+b'\0'+g[11:],
              g[:14]+b'\0'+g[15:],g[:15]+b'\0'+g[16:],g[:16]+g[15:16]+g[17:]]:
        require(run(b)==2)
    print('Prime 17: accepted the intact stream and rejected 8 corruptions.')

if __name__=='__main__':
    rows()
    windows()
    streams()
