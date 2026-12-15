import GridKernel
import Mathlib.Tactic.Ring

/- Every bit used to witness a possible trajectory survives the parallel
   moves. Only implications are needed for the upper bound. -/
namespace DecimalGrid

def Has (x i : Nat) : Prop := x.testBit i = true

theorem both {x y i : Nat} (a : Has x i) (b : Has y i) : Has (x &&& y) i := by
  simp only [Has,Nat.testBit_and,Bool.and_eq_true] at *
  exact ⟨a,b⟩

theorem keepL {x i : Nat} (y : Nat) (h : Has x i) : Has (x ||| y) i := by
  simp [Has] at *
  exact Or.inl h

theorem keepR {y i : Nat} (x : Nat) (h : Has y i) : Has (x ||| y) i := by
  simp [Has] at *
  exact Or.inr h

theorem leftBit {x i : Nat} (b : Nat) (h : Has x i) : Has (x <<< b) (i+b) := by
  simp [Has] at *
  exact h

theorem rightBit {x i b : Nat} (h : Has x (i+b)) : Has (x >>> b) i := by
  simpa only [Has,Nat.testBit_shiftRight,Nat.add_comm b i] using h

theorem ones_on {w i : Nat} (h : i < w) : Has (ones w) i := by
  simp [Has,ones,h]

theorem tile_on {x i q h : Nat} (step : Nat) (b : Has x i) (hq : q < 2^h) :
    Has (tile step x h) (step*q+i) := by
  induction h generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    simpa [tile,this] using b
  | succ h ih =>
    rw [Nat.pow_succ] at hq
    rw [tile]
    by_cases s : q < 2^h
    · exact keepL _ (ih s)
    · have u := leftBit (step*2^h) (ih (q:=q-2^h) (by omega))
      rw [show step * (q-2^h) + i + step*2^h = step*q+i by
          rw [Nat.add_right_comm,← Nat.mul_add,Nat.sub_add_cancel (by omega)]] at u
      exact keepR _ u

theorem mask_on {p a h i : Nat} (m : Nat) (hp : p < 2^h) (hi : i<a) :
    Has (mask m a h) (2*m*a*p+i) :=
  tile_on _ (ones_on hi) hp

theorem copies_on {x i k m : Nat} (step : Nat) (hk : k < m) (b : Has x i) :
    Has (copies x step m) (i+k*step) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [copies]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with t|rfl
    · exact keepL _ (ih t)
    · exact keepR _ (leftBit _ b)

theorem fold_on {x i k m : Nat} (step : Nat) (hk : k < m) (b : Has x (i+k*step)) :
    Has (foldBlocks x step m) i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [foldBlocks]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with t|rfl
    · exact keepL _ (ih t)
    · exact keepR _ (rightBit b)

theorem scatter_on {m j h x p i : Nat} (hm : 0 < m) (hp : p < 2^h) (hi : i < 2^j)
    (b : Has x (m*p*2^j+i)) :
    Has (scatter m j h x) (m*(p*2^j+i)) := by
  induction j generalizing h p i x with
  | zero => simpa [show i = 0 by simpa using hi,scatter] using b
  | succ j ih =>
    rw [Nat.pow_succ] at hi
    rw [Nat.pow_succ] at b
    rw [scatter,Nat.pow_succ]
    by_cases lo : i < 2^j
    · rw [show p * (2^j*2) = (2*p)*2^j by ring]
      apply ih (h:=h+1) (p:=2*p) (i:=i) (by rw [Nat.pow_succ]; omega) lo
      apply keepL
      refine both (by convert b using 1; ring) ?_
      convert mask_on m hp lo using 1
      ring
    · let r := i-2^j
      have e : i = r+2^j := by unfold r; omega
      have hr : r < 2^j := by unfold r; omega
      rw [show p * (2^j*2) + i = (2*p+1)*2^j+r by rw [e];ring]
      apply ih (h:=h+1) (p:=2*p+1) (i:=r) (by rw [Nat.pow_succ]; omega) hr
      apply keepR
      apply both
      · convert leftBit ((m-1)*2^j) b using 1
        rw [e, Nat.sub_mul,one_mul]
        have hmul : 2^j ≤ m*2^j := Nat.le_mul_of_pos_left _ hm
        rw [show m*p*(2^j*2)+(r+2^j)+(m*2^j-2^j) = m*p*(2^j*2)+r+m*2^j by omega]
        ring
      · convert leftBit (m*2^j) (mask_on m hp hr) using 1
        ring

end DecimalGrid
#print axioms DecimalGrid.scatter_on
#print axioms DecimalGrid.fold_on
#print axioms DecimalGrid.copies_on
