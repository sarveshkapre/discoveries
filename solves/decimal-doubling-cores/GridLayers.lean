import GridWindow

namespace DecimalGrid

/-- A positive-width decimal modulus. The witness is one less than the width. -/
def Decimal (q : Nat) := ∃ w : Nat, 10^(w+1) = q+1

/-- At layer t consider all rotations of the t-th double. -/
def Layer (a q t x : Nat) := ∃ j : Nat, 10^j*(2^t*a)%q = x

def Clear (x q : Nat) := (100*x/q)%11 ≠ 0
def Through (a q T : Nat) := ∀ t ≤ T, ∀ x, Layer a q t x → Clear x q
def Forever (a q : Nat) := ∀ t x, Layer a q t x → Clear x q

variable {a q t x : Nat}

theorem layer_bound (pos : 0 < q) (h : Layer a q t x) : x < q := by
  obtain ⟨j,rfl⟩ := h
  exact Nat.mod_lt _ pos

theorem layer_two (h : Layer a q t x) : Layer a q (t+1) (2*x%q) := by
  obtain ⟨j,rfl⟩ := h
  refine ⟨j,?_⟩
  rw [Nat.mul_mod_mod,Nat.pow_succ]
  congr 1
  ring

theorem layer_five (h : Layer a q (t+1) x) : Layer a q t (5*x%q) := by
  obtain ⟨j,rfl⟩ := h
  refine ⟨j+1,?_⟩
  rw [Nat.mul_mod_mod,Nat.pow_succ,Nat.pow_succ]
  congr 1
  ring

theorem layer_before (h : Layer a q (t+1) x) :
    ∃ y, Layer a q t y ∧ 2*y%q = x := by
  obtain ⟨j,rfl⟩ := h
  refine ⟨_,⟨j,rfl⟩,?_⟩
  rw [Nat.mul_mod_mod,Nat.pow_succ]
  congr 1
  ring

theorem rotate_wrap {w : Nat} (hw : 10^(w+1) = q+1) (y : Nat) :
    (10^(w+1)*y)%q = y%q := by
  rw [hw, Nat.add_mul, Nat.one_mul,Nat.add_comm,Nat.add_mul_mod_self_left]

theorem layer_after (dec : Decimal q) (h : Layer a q t x) :
    ∃ y, Layer a q (t+1) y ∧ 5*y%q=x := by
  obtain ⟨j,rfl⟩ := h
  obtain ⟨w,hw⟩ := dec
  refine ⟨_,⟨j+w,rfl⟩,?_⟩
  rw [Nat.mul_mod_mod]
  calc
    _ = (10^(w+1)*(10^j*(2^t*a)))%q := by
      congr 1
      rw [Nat.pow_add,Nat.pow_succ,Nat.pow_succ]
      ring
    _ = _ := rotate_wrap hw _

def Holds (a q t maskAtTime : Nat) :=
  ∀ x, Layer a q t x → Has maskAtTime (atGrid x q)

theorem down_keeps {z : Nat} (pos : 0 < q) (dec : Decimal q) (h : Holds a q (t+1) z) :
    Holds a q t (down z) := by
  intro b hb
  obtain ⟨c,hc,hcb⟩ := layer_after dec hb
  have right := step_point c q (m:=5) (w:=163840) (by decide) (by decide)
  rw [hcb] at right
  exact both (pull_on (by decide) (by decide) (by decide) (cell_lt (layer_bound pos hb))
      (h _ (layer_two hb)) (step_point b q (by decide) (by decide)))
    (push_on (by decide) (by decide) (by decide) (cell_lt (layer_bound pos hc)) (h c hc) right)

theorem up_keeps {z : Nat} (pos : 0 < q) (h : Holds a q t z) :
    Holds a q (t+1) (up z) := by
  intro b hb
  obtain ⟨c,hc,hcb⟩ := layer_before hb
  have right := step_point c q (m:=2) (w:=409600) (by decide) (by decide)
  rw [hcb] at right
  exact both (pull_on (by decide) (by decide) (by decide) (cell_lt (layer_bound pos hb))
      (h _ (layer_five hb)) (step_point b q (by decide) (by decide)))
    (push_on (by decide) (by decide) (by decide) (cell_lt (layer_bound pos hc)) (h c hc) right)

def Bounds (a q : Nat) (f : Nat → Nat) := ∀ t ≤ 37, Holds a q t (f t)

theorem sweep_keeps {f : Nat → Nat} (pos : 0 < q) (dec : Decimal q) (h : Bounds a q f) :
    Bounds a q (sweep f) := by
  have right : ∀ k ≤ 37, Holds a q (37-k) (rightToLeft f k) := by
    intro k hk
    induction k with
    | zero => exact h 37 (by decide)
    | succ k ih =>
      have u := ih (by omega)
      rw [show 37-k = 37-(k+1)+1 by omega] at u
      exact fun b hb => both (h _ (by omega) b hb) (down_keeps pos dec u b hb)
  have r : Bounds a q (fun t => rightToLeft f (37-t)) := by
    intro k hk
    have u := right (37-k) (by omega)
    rwa [show 37-(37-k)=k by omega] at u
  intro k hk
  induction k with
  | zero => exact r 0 (by decide)
  | succ k ih =>
    exact fun b hb => both (r _ hk b hb) (up_keeps pos (ih (by omega)) b hb)

theorem window_bound (pos : 0 < q) (dec : Decimal q) (h : Through a q 37) :
    Holds a q 15 (encode candidates) := by
  have all_sweeps : ∀ k, Bounds a q (strip k) := by
    intro k
    induction k with
    | zero => exact fun t ht b hb => digit_mask (layer_bound pos hb) (h t ht b hb)
    | succ k ih => exact sweep_keeps pos dec ih
  rw [← window_checked]
  exact all_sweeps 7 15 (by decide)

end DecimalGrid
#print axioms DecimalGrid.window_bound
