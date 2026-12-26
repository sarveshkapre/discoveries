"""Write the arithmetic certificate for BernCore.lean using only Python 3."""
from pathlib import Path
from math import prod,isqrt
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(20000)
def prime(k):
    return k>=2 and all(k%i for i in range(2,isqrt(k)+1))

def contributions(N):
    # D is a possible common denominator, tested at every step by exact division.
    D=prod(i for i in range(2,N+1) if prime(i))
    # B1(1)=1/2. For later even n, (n+1)B_n(1)=n+1-sum C(n+1,j)B_j(1).
    z=[D,D//2]
    prim=1
    total=D+z[1]
    target={}
    for n in range(2,N):
        if prime(n):prim*=n
        if n%2: denB=0
        else:
            c=1
            denB=(n+1)*D-D-(n+1)*z[1]
            for i in range(2,n,2):
                c=c*(n+3-i)*(n+2-i)//((i-1)*i)
                denB-=c*z[i]
            denB,r=divmod(denB,n+1)
            assert r==0
        z.append(denB)
        total+=denB*prim
        if n+1 in [3,5,7,9,11,13,15,1587,1588,1589,1590]:
            out,r=divmod(total*(prim*(n+1) if prime(n+1) else prim),D)
            assert r==0
            target[n+1]=out

    return D,z,total

N=1589
D,z,a=contributions(N)
q,r=divmod(-a,1709**2)
assert not r and q>0 and len(z)==N
out=Path(__file__).resolve().parent
def write(name,s): (out/(name+'.lean')).write_text(s.rstrip()+'\n')
header='set_option maxRecDepth 30000\nset_option maxHeartbeats 0\nnamespace PrimBern\n'
data='import BernCore\n'+header+f'def D : ℕ := {D}\ndef Q : ℕ := {q}\n'
for var,sgn in [('L',1),('R',-1)]:
    ss=[str(max(sgn*x,0)) for x in z]
    k=0
    for i in reversed(range(0,len(ss),40)):
        name=var+str(i) if i else var
        tail=var+str(i+40) if k else '[]'
        data+=f'def {name} : List ℕ := '+' ::\n  '.join(ss[i:i+40])+f' :: {tail}\n'
        k+=1
write('BernData',data+'end PrimBern')
def chunkname(i):return 'cert'+str(i)
rows='import BernData\n'+header
ends=[]
for i in range(0,N,16):
    k=min(N-i,16)
    rows+=f'theorem {chunkname(i)} : block D L R {i} {k} = true := by decide +kernel\n'
    ends.append(f'  · exact rows {chunkname(i)} i (by omega) (by omega)\n')
write('BernRows',rows+'end PrimBern')
write('BernFinal','import BernRows\n'+header+'''
theorem hpref : pref 1589 = D := by decide +kernel
theorem hweighted : weighted 0 1 1589 R = weighted 0 1 1589 L + Q*1709^2 := by decide +kernel

theorem all_rows (i : ℕ) (hi : i < 1589) : validRow D L R i = true := by
'''+''.join('  by_cases h'+str(i)+' : i < '+str(i+16)+'\n'+ends[i//16] for i in range(0,N-16,16))+'  exact rows cert1584 i (by omega) (by omega)\n'+'''
theorem evaluation : value 1589 = -(Q : ℚ) * (1709 : ℕ)^2 := by
  rw [value_eq hpref all_rows, hweighted]
  push_cast
  ring

theorem witness :
    ∃ z : ℤ, value 1589 = z ∧ (1709 : ℤ)^2 ∣ z ∧ ¬Squarefree z :=
  kills (p := 1709) (by decide) evaluation

theorem conjecture_false :
    ¬ ∀ n : ℕ, 7 ≤ n → ∃ z : ℤ, value n = z ∧ Squarefree z := by
  intro h
  obtain ⟨z,hz,_,hn⟩ := witness
  obtain ⟨w,hw,hs⟩ := h 1589 (by decide)
  exact hn ((Rat.intCast_inj.mp (hw.symm.trans hz)) ▸ hs)
#print axioms witness
#print axioms conjecture_false
end PrimBern
''')
