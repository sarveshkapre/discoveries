import SquareGrid
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Basic

/-! From the two angle alternatives in the text to all admissible unequal
intervals. N denotes the number of sides, including the case 2 mod 4. -/
namespace SquareTypes
set_option maxHeartbeats 2500000

@[ext] structure R where
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ
deriving DecidableEq

def Normal (N : ℕ) (r : R) : Prop :=
  0 < N ∧ 2 ∣ N ∧
  r.k < r.i ∧ r.j < r.l ∧ r.l ≤ r.k ∧
  0 < r.i + r.j ∧ 0 < r.k + r.l ∧
  2*(r.i+r.k) ≤ N ∧
  r.i%2 = r.j%2 ∧ r.k%2 = r.l%2 ∧
  (r.i-r.k)%2 = (N/2:ℕ)%2

def permutes (x y z a b c : ℤ) : Prop :=
   (x=a ∧ y=b ∧ z=c) ∨ (x=a ∧ y=c ∧ z=b) ∨
   (x=b ∧ y=a ∧ z=c) ∨ (x=b ∧ y=c ∧ z=a) ∨
   (x=c ∧ y=a ∧ z=b) ∨ (x=c ∧ y=b ∧ z=a)

def Triangles (N : ℕ) (r : R) : Prop :=
  ∃ x : ℤ, 0 < x ∧ 6*x < N ∧ 3*r.i = N+3*x ∧
    permutes (3*r.j) (-3*r.k) (-3*r.l) (3*x-N) (-3*x) 0

def Grid (N : ℕ) (r : R) : Prop :=
  ∃ a b c d : ℕ, SquareGrid.Realizable a b c d ∧
     30*r.i = (15-(a:ℤ))*N ∧ 30*r.j = (15-(b:ℤ))*N ∧
     30*r.k = (15-(c:ℤ))*N ∧ 30*r.l = (15-(d:ℤ))*N

def Fits (N : ℕ) (r : R) := Normal N r ∧ (Triangles N r ∨ Grid N r)

def family (N t : ℕ) : R :=
  ⟨(N:ℤ)/3+2*t,2*(t:ℤ)-(N:ℤ)/3,2*t,0⟩

def special (N : ℕ) (a b c d : ℤ) : R :=
  let q := (N:ℤ)/30
  ⟨a*q,b*q,c*q,d*q⟩

def One (N : ℕ) := special N 9 (-5) 3 0
def Two (N : ℕ) := special N 9 (-3) 5 0
def Three (N : ℕ) := special N 9 0 5 3
def Four (N : ℕ) := special N 11 (-5) 3 1

def Listed (N : ℕ) (r : R) : Prop :=
  (12 ∣ N ∧ ∃ t : ℕ, 0 < t ∧ 24*t ≤ N ∧ r = family N t) ∨
  (0 < N ∧ 60 ∣ N ∧ (r=One N ∨ r=Two N ∨ r=Three N ∨ r=Four N))

theorem triangle_case (N : ℕ) (r : R) (hn : Normal N r)
    (ht : Triangles N r) : Listed N r := by
  rcases ht with ⟨x,hx,hx',hi,ht⟩
  unfold Normal at hn
  unfold permutes at ht
  left
  refine ⟨by omega, r.k.toNat/2, by omega, by omega, ?_⟩
  ext <;> simp only [family] <;> omega

theorem grid_case (N : ℕ) (r : R) (hn : Normal N r)
    (hg : Grid N r) : Listed N r := by
  rcases hg with ⟨a,b,c,d,h,hi,hj,hk,hl⟩
  rw [SquareGrid.exact] at h
  simp only [SquareGrid.table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  unfold Normal at hn
  rcases h with h|h|h|h|h|h
  all_goals
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    norm_num at hi hj hk hl
  · left
    refine ⟨by omega, r.k.toNat/2, by omega, by omega, ?_⟩
    ext <;> simp only [family] <;> omega
  · right
    refine ⟨by omega,by omega,Or.inr <| Or.inr <| Or.inr ?_⟩
    ext <;> simp only [Four,special] <;> omega
  · left
    refine ⟨by omega, r.k.toNat/2, by omega, by omega, ?_⟩
    ext <;> simp only [family] <;> omega
  · right
    refine ⟨by omega,by omega,Or.inr <| Or.inr <| Or.inl ?_⟩
    ext <;> simp only [Three,special] <;> omega
  · right
    refine ⟨by omega,by omega,Or.inr <| Or.inl ?_⟩
    ext <;> simp only [Two,special] <;> omega
  · right
    refine ⟨by omega,by omega,Or.inl ?_⟩
    ext <;> simp only [One,special] <;> omega

theorem characterization (N : ℕ) (r : R) : Fits N r ↔ Listed N r := by
  constructor
  · rintro ⟨hn,ht|hg⟩
    · exact triangle_case N r hn ht
    · exact grid_case N r hn hg
  · rintro (⟨hd,t,ht,hN,rfl⟩ | ⟨hp,hd,h⟩)
    · constructor
      · simp only [Normal,family]; omega
      · left
        refine ⟨(2:ℤ)*t, ?_, ?_, ?_, Or.inl ⟨?_,?_,?_⟩⟩
        all_goals try simp only [family]
        all_goals omega
    · rcases h with rfl|rfl|rfl|rfl
      all_goals
        constructor
        · simp only [Normal,One,Two,Three,Four,special]; omega
        right
      · refine ⟨6,20,12,15,?_,?_⟩
        · unfold SquareGrid.Realizable; decide +kernel
        · norm_num [One,special]; omega
      · refine ⟨6,18,10,15,?_,?_⟩
        · unfold SquareGrid.Realizable; decide +kernel
        · norm_num [Two,special]; omega
      · refine ⟨6,15,10,12,?_,?_⟩
        · unfold SquareGrid.Realizable; decide +kernel
        · norm_num [Three,special]; omega
      · refine ⟨4,20,12,14,?_,?_⟩
        · unfold SquareGrid.Realizable; decide +kernel
        · norm_num [Four,special]; omega

theorem all_asymmetric {N : ℕ} {r : R} (h : Fits N r) :
    4 ∣ N ∧ r.j < r.i ∧ r.l < r.k := by
  rw [characterization] at h
  rcases h with ⟨hd,t,ht,hn,rfl⟩|⟨hp,hd,h⟩
  · simp only [family]; omega
  · rcases h with rfl|rfl|rfl|rfl <;>
      simp only [One,Two,Three,Four,special] <;> omega

end SquareTypes
#print axioms SquareTypes.characterization
#print axioms SquareTypes.all_asymmetric
