import QuintCount

/-! Only two linear errors accumulate. The first compares the count after
the jump with 4/7. The second concerns the term immediately before it. -/
namespace SignedGreedy.Quint
variable {r j x : ℕ} {a : ℕ → ℤ}

def numer (r : ℕ) := 4*factor r
def denom (r : ℕ) := 6*factor r+1
def lossLow (r : ℕ) : ℤ := -286874-597024*r
def stepLow (r : ℕ) : ℤ := 111962+233280*r
def lossHigh (r : ℕ) := quad r 19619161961 81696776376 85049035776
def stepHigh (r : ℕ) := quad r 5021983818 20911017024 21767823360
def low (r j : ℕ) := lossLow r+stepLow r*j
def high (r j : ℕ) := lossHigh r+stepHigh r*j

theorem sizes (r : ℕ) : 0<numer r ∧ 1≤denom r ∧ 4*denom r<7*numer r ∧
    0<resetEnd r ∧ 3 ≤ resetEnd r := by
  unfold numer denom factor resetEnd
  omega

theorem errors (r j : ℕ) :
    7*rank r j-4*(right r j+1)=low r j ∧
    numer r*(right r j-width r j+1)-denom r*(rank r j-1)=high r j := by
  induction j with
  | zero =>
    simp only [low,high,lossLow,lossHigh,numer,denom,rank,right,width,initialX,initialC,
      initialG,quad,factor,Nat.cast_zero]
    constructor <;> ring
  | succ j ih =>
    obtain ⟨l,h⟩ := ih
    rw [rank,right,width]
    simp only [low,high,Nat.cast_succ] at *
    rw [mul_add (stepLow r),mul_add (stepHigh r),← add_assoc,← add_assoc (lossHigh r),
      ← l,← h]
    unfold nextX nextG numer denom stepLow stepHigh quad more shift loss factor
    constructor <;> ring

theorem bottom_count (g : Greedy (rule (coef r)) a) (j : ℕ) :
    7*(countTo a (bottom r j):ℤ)-4*bottom r j=low r j := by
  obtain ⟨h,t⟩ := at_bottom g j
  rw [h,t];exact (errors r j).1

theorem crest_count (g : Greedy (rule (coef r)) a) (j x : ℕ)
    (lo : crest r j ≤ x) (hi : x < bottom r (j+1)) :
    numer r*crest r j-denom r*(countTo a x:ℤ)=high r (j+1) := by
  obtain ⟨h,t⟩ := at_gap g j x lo hi
  rw [h,t];exact (errors r (j+1)).2

/-- A single late-stage cutoff works for the whole family. -/
theorem margins (r : ℕ) (h : 128 ≤ j) :
    15*resetEnd r ≤ low r j ∧ 3 ≤ low r (j+1) ∧
    (numer r+denom r)*resetEnd r+denom r ≤ high r (j+1) := by
  have nn := sq_nonneg (r:ℤ)
  have f : 0 ≤ stepLow r := by unfold stepLow;omega
  have q : 0 ≤ stepHigh r := by unfold stepHigh quad; omega
  have a : (128:ℤ) ≤ j := by omega
  have b : (129:ℤ) ≤ ((j+1:ℕ):ℤ) := by omega
  have c := mul_le_mul_of_nonneg_left a f
  have d := mul_le_mul_of_nonneg_left b f
  have e := mul_le_mul_of_nonneg_left b q
  unfold low high
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (add_le_add_right c _)
    unfold resetEnd stepLow lossLow;omega
  · apply le_trans _ (add_le_add_right d _)
    unfold stepLow lossLow;omega
  · apply le_trans _ (add_le_add_right e _)
    unfold numer denom resetEnd factor stepHigh lossHigh quad
    ring_nf
    omega

end SignedGreedy.Quint
