import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- A continuant with positive rational edge weights recovers the
transition probabilities at 1. The graph interpretation, interlacing
argument and final clearing of denominators are in the paper. -/
namespace SinkPaths

def cont (w : ℕ → ℚ) (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | j+2 => x * cont w x (j+1) - w (j+1) * cont w x j

def right (w : ℕ → ℚ) (j : ℕ) : ℚ := cont w 1 (j+1) / cont w 1 j

def size (p : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => size p j * p (j+1) / (1-p (j+1))

def edge (s : ℕ → ℚ) (j : ℕ) := s (j+1) / (s j + s (j+1))

def matching (p : ℕ → ℚ) (t : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | j+2 => matching p t (j+1) + (t-1) * (p j*(1-p (j+1))) * matching p t j

def weights (p : ℕ → ℚ) (i : ℕ) : ℚ := p (i-1) * (1-p i)

structure Data (n : ℕ) (w : ℕ → ℚ) : Prop where
  positive : ∀ i : ℕ, i < n → 0 < w (i+1)
  interior : ∀ j : ℕ, j ≤ n → 0 < cont w 1 j
  boundary : cont w 1 (n+1) = 0

variable {n : ℕ} {w : ℕ → ℚ}

theorem start (w : ℕ → ℚ) : right w 0 = 1 := by
  simp [right, cont]

theorem finish (h : Data n w) : right w n = 0 := by
  simp [right,h.boundary]

theorem recover (h : Data n w) (i : ℕ) (hi : i < n) :
    right w i * (1-right w (i+1)) = w (i+1) := by
  have a := (h.interior i hi.le).ne'
  have b := (h.interior (i+1) hi).ne'
  unfold right
  simp only [cont]
  field_simp
  ring

theorem rt_pos (h : Data n w) {i : ℕ} (hi : i < n) : 0 < right w i :=
  div_pos (h.interior (i+1) hi) (h.interior i hi.le)

theorem lt_unit (h : Data n w) {i : ℕ} (hi : i < n) : right w (i+1) < 1 := by
  have a := h.positive i hi
  rw [← recover h i hi] at a
  by_contra! he
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (rt_pos h hi).le (sub_nonpos.mpr he))) a

theorem size_pos (h : Data n w) {j : ℕ} (hj : j < n) : 0 < size (right w) j := by
  induction j with
  | zero => simp [size]
  | succ j ih =>
    rw [size]
    have hj' : j < n := by omega
    exact div_pos (mul_pos (ih hj') (rt_pos h hj)) (sub_pos.mpr (lt_unit h hj'))

theorem recover_edge (h : Data n w) (i : ℕ) (hi : i+1 < n) :
    edge (size (right w)) i = right w (i+1) := by
  have si := (size_pos h (show i < n by omega))
  have sj := size_pos h hi
  have b : 0 < 1-right w (i+1) := sub_pos.mpr (lt_unit h (by omega))
  apply (div_eq_iff (add_pos si sj).ne').mpr
  simp only [size]
  field_simp
  ring

theorem evaluate (p : ℕ → ℚ) (x : ℚ) (hx : x ≠ 0) (j : ℕ) :
    cont (weights p) x j = x^j * matching p (1-1/x^2) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [cont,matching]
  | one => simp [cont,matching]
  | more j a b =>
    rw [cont, matching, a, b]
    simp only [weights, Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

theorem reconstruct (h : Data n w) (x : ℚ) (hx : x ≠ 0) :
    cont w x (n+1) = x^(n+1) * matching (right w) (1-1/x^2) (n+1) := by
  have e (j : ℕ) (hj : j ≤ n+1) : cont w x j = cont (weights (right w)) x j := by
    induction j using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more j a b =>
      simp only [cont, a (by omega), b (by omega)]
      rw [weights, Nat.add_sub_cancel, recover h j (by omega)]
  exact (e _ le_rfl).trans (evaluate _ _ hx _)

#print axioms start
#print axioms finish
#print axioms recover
#print axioms size_pos
#print axioms recover_edge
#print axioms evaluate
#print axioms reconstruct
end SinkPaths
