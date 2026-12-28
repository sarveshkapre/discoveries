import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.ChainOfFn
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hardin's four-letter windows with a strict middle gap

The entries of a suffix table are affine sums of functions of single
letters on each order type. A normalization saves one coordinate.
We realize the continuation count in dimension 7k-4 over the integers.
-/

noncomputable section

namespace MiddleGap

open Finset Polynomial
open scoped Classical

variable {k n a b c x y d : ℕ}

/-- No partition into two pairs has the max of the first equal to the
    min of the second. Both directions of each pairing are included. -/
def gap (a b c d : ℕ) : Prop :=
  max a b ≠ min c d ∧ max a c ≠ min b d ∧ max a d ≠ min b c ∧
  max b c ≠ min a d ∧ max b d ≠ min a c ∧ max c d ≠ min a b

instance (a b c d : ℕ) : Decidable (gap a b c d) := by unfold gap; infer_instance

/-! ## Coordinates of the smaller space -/

abbrev Slot (k : ℕ) := (Fin 4 × Fin (k - 1)) ⊕ (Fin 3 × Fin k)
abbrev State (k : ℕ) := Slot k → ℤ

private def narrow (v : State k) (i : Fin 4) (x : ℕ) :=
  if h : 0 < x ∧ x < k then v (.inl (i, ⟨x - 1, by omega⟩)) else 0

private def wide (v : State k) (i : Fin 3) (x : ℕ) :=
  if h : x < k then v (.inr (i, ⟨x, h⟩)) else 0

private def p (v : State k) := narrow v 0
private def q (v : State k) := narrow v 1
private def s (v : State k) := narrow v 2
private def Q (v : State k) := narrow v 3
private def t (v : State k) (y : ℕ) := wide v 0 (y - 1)
private def P (v : State k) := wide v 1
private def A (v : State k) (y : ℕ) := wide v 2 (y - 1)

private def high (k : ℕ) (f : ℕ → ℤ) (x : ℕ) := ∑ d ∈ Ico (x + 1) (k + 1), f d
private def back (k : ℕ) (f : ℕ → ℤ) (x : ℕ) := ∑ d ∈ Ico 1 (x + 1), f (k - d)

private def r (v : State k) (x : ℕ) := ((k : ℤ) - x) * P v x + high k (Q v) x

private def twin (v : State k) (x y : ℕ) := t v y - x * P v (k - y) - back k (Q v) x

/-- For a suffix a,x,y with x < y, only the relative position of a
    decides which expression applies. -/
private def pair (v : State k) (a x y : ℕ) :=
  if a < x then s v x + t v y
  else if a = x then twin v x y
  else if a < y then p v x + t v y - Q v (k - a)
  else if a = y then p v x + r v (k - y)
  else p v x + q v y

def read (v : State k) (a b c : ℕ) :=
  if b < c then pair v a b c
  else if c < b then pair v (k - a) (k - b) (k - c)
  else if a < b then A v b
  else if b < a then A v (k - b)
  else 0

private def f (v : State k) (x : ℕ) :=
  r v x - x * Q v x + high k (t v) (k - x) - back k (q v) x

private def g (v : State k) (y : ℕ) :=
  y * p v (k - y) + back k (q v) (y - 1) + ((k : ℤ) - y) * s v y + high k (t v) y

private def h (v : State k) (x : ℕ) := high k (twin v x) x

/-- Subtracting r(0) from f ensures the next p(0) is zero.
    The three compensating shifts cancel on every suffix. -/
private def advance (v : State k) : State k
  | .inl (i, j) =>
    let x := j.val + 1
    match i.val with
    | 0 => f v x - r v 0
    | 1 => g v x + r v 0
    | 2 => f v x - r v x
    | _ => q v x - r v 0
  | .inr (i, j) =>
    let x := j.val
    match i.val with
    | 0 => g v (x + 1) + A v (x + 1) - p v (k - (x + 1))
    | 1 => p v x + r v 0
    | _ => h v (k - (x + 1))

private theorem narrow_add (v w : State k) (i : Fin 4) (x : ℕ) :
    narrow (v + w) i x = narrow v i x + narrow w i x := by
  unfold narrow
  split <;> simp

private theorem wide_add (v w : State k) (i : Fin 3) (x : ℕ) :
    wide (v + w) i x = wide v i x + wide w i x := by
  unfold wide
  split <;> simp

private theorem advance_add (v w : State k) : advance (v + w) = advance v + advance w := by
  funext i
  rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;>
    simp [advance, f, g, h, r, twin, high, back, p, q, s, t, A, P, Q, narrow_add, wide_add,
      mul_add, sum_add_distrib, sum_sub_distrib] <;> ring

private def linearize {M N : Type} [AddCommGroup M] [AddCommGroup N] (u : M → N)
    (hu : ∀ a b, u (a + b) = u a + u b) : M →ₗ[ℤ] N :=
  AddMonoidHom.toIntLinearMap
    { toFun := u
      map_zero' := by simpa using (hu 0 0).symm
      map_add' := hu }

def step (k : ℕ) : Module.End ℤ (State k) := linearize advance advance_add

private theorem read_add (v w : State k) (a b c : ℕ) :
    read (v + w) a b c = read v a b c + read w a b c := by
  have hep (a b c : ℕ) : pair (v + w) a b c = pair v a b c + pair w a b c := by
    unfold pair
    split_ifs <;>
      simp only [twin, r, high, back, s, t, p, q, P, Q, narrow_add, wide_add, mul_add,
        sum_add_distrib] <;> ring
  unfold read
  split_ifs <;> simp [hep, A, wide_add]

section Coordinates

variable (v : State k)

private theorem next_p (hx : x < k) : p (advance v) x = f v x - r v 0 := by
  by_cases hz : x = 0
  · subst x
    simp [p, narrow, f, high, back]
  simp [p, narrow, Nat.pos_of_ne_zero hz, hx, advance, Nat.sub_add_cancel (by omega : 1 ≤ x)]

private theorem next_q (hx : 0 < x) (hk : x < k) :
    q (advance v) x = g v x + r v 0 := by
  simp [q, narrow, hx, hk, advance, Nat.sub_add_cancel hx]

private theorem next_s (hx : 0 < x) (hk : x < k) :
    s (advance v) x = f v x - r v x := by
  simp [s, narrow, hx, hk, advance, Nat.sub_add_cancel hx]

private theorem next_Q (hx : 0 < x) (hk : x < k) :
    Q (advance v) x = q v x - r v 0 := by
  simp [Q, narrow, hx, hk, advance, Nat.sub_add_cancel hx]

private theorem next_P (hx : x < k) : P (advance v) x = p v x + r v 0 := by
  simp [P, wide, hx, advance]

private theorem next_t (hy : 0 < y) (hk : y ≤ k) :
    t (advance v) y = g v y + A v y - p v (k - y) := by
  simp [t, wide, show y - 1 < k by omega, advance, Nat.sub_add_cancel hy]

private theorem next_A (hy : 0 < y) (hk : y ≤ k) :
    A (advance v) y = h v (k - y) := by
  simp [A, wide, show y - 1 < k by omega, advance, Nat.sub_add_cancel hy]

private theorem next_twin (hxy : x < y) (hk : y ≤ k) :
    twin (advance v) x y =
      g v y + A v y - p v (k - y) - x * p v (k - y) - back k (q v) x := by
  have hb : back k (Q (advance v)) x = back k (q v) x - x * r v 0 := by
    unfold back
    have he (d) (hd : d ∈ Ico 1 (x + 1)) : Q (advance v) (k - d) = q v (k - d) - r v 0 := by
      have := mem_Ico.mp hd
      exact next_Q v (by omega) (by omega)
    rw [sum_congr rfl he, sum_sub_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel,
      nsmul_eq_mul]
  unfold twin
  rw [next_t v (by omega) hk, next_P v (by omega), hb]
  ring

private theorem next_r (hy : 0 < y) (hk : y ≤ k) :
    r (advance v) (k - y) =
      y * p v (k - y) + back k (q v) (y - 1) + r v 0 := by
  have hb : high k (Q (advance v)) (k - y) =
      back k (q v) (y - 1) - ((y : ℤ) - 1) * r v 0 := by
    unfold high back
    rw [sum_Ico_succ_top (by omega : k - y + 1 ≤ k), Nat.sub_add_cancel hy,
      sum_Ico_reflect (q v) 1 (by omega : y ≤ k + 1),
      show k + 1 - y = k - y + 1 by omega, Nat.add_sub_cancel]
    have he (d) (hd : d ∈ Ico (k - y + 1) k) : Q (advance v) d = q v d - r v 0 := by
      have := mem_Ico.mp hd
      exact next_Q v (by omega) (by omega)
    rw [sum_congr rfl he, sum_sub_distrib, sum_const, Nat.card_Ico,
      show k - (k - y + 1) = y - 1 by omega, nsmul_eq_mul, Nat.cast_sub hy]
    simp [Q, narrow]
  rw [r, next_P v (by omega), hb, Nat.cast_sub hk]
  ring

end Coordinates

/-! ## Splitting an extension by its new letter -/

abbrev Table := ℕ → ℕ → ℕ → ℤ

def extend (k : ℕ) (w : Table) (a b c : ℕ) :=
  ∑ d ∈ range (k + 1), if gap a b c d then w b c d else 0

def reflected (k : ℕ) (w : Table) :=
  ∀ a b c, a ≤ k → b ≤ k → c ≤ k → w (k - a) (k - b) (k - c) = w a b c

private theorem read_reflected (v : State k) : reflected k (read v) := by
  intro a b c ha hb hc
  unfold read
  simp only [Nat.sub_sub_self ha, Nat.sub_sub_self hb, Nat.sub_sub_self hc]
  split_ifs <;> first | rfl | omega

private theorem gap_rev (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) (hd : d ≤ k) :
    gap (k - a) (k - b) (k - c) (k - d) ↔ gap a b c d := by
  have swap {i j l m : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hl : l ≤ k) (hm : m ≤ k) :
      max (k - i) (k - j) ≠ min (k - l) (k - m) ↔ max l m ≠ min i j := by omega
  unfold gap
  rw [swap ha hb hc hd, swap ha hc hb hd, swap ha hd hb hc, swap hb hc ha hd,
    swap hb hd ha hc, swap hc hd ha hb]
  tauto

private theorem extend_reflected {w : Table} (hw : reflected k w) :
    reflected k (extend k w) := by
  intro a b c ha hb hc
  unfold extend
  rw [← sum_range_reflect _ (k + 1), Nat.add_sub_cancel]
  apply sum_congr rfl
  intro d hd
  have hd' := Nat.le_of_lt_succ (mem_range.mp hd)
  simp only [gap_rev ha hb hc hd', hw b c d hb hc hd']

private theorem enough {u w : Table} (hu : reflected k u) (hw : reflected k w)
    (up : ∀ a x y, a ≤ k → x < y → y ≤ k → u a x y = w a x y)
    (eq : ∀ a b, a ≤ b → b ≤ k → u a b b = w a b b)
    (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) : u a b c = w a b c := by
  rcases lt_trichotomy b c with hbc | hbc | hbc
  · exact up _ _ _ ha hbc hc
  · subst c
    by_cases h : a ≤ b
    · exact eq _ _ h hb
    rw [← hu _ _ _ ha hb hb, ← hw _ _ _ ha hb hb]
    exact eq _ _ (by omega) (by omega)
  rw [← hu _ _ _ ha hb hc, ← hw _ _ _ ha hb hc]
  exact up _ _ _ (by omega) (by omega) (by omega)

/-- In a rising pair x < y, three distinct old letters forbid just their
    median. Ties impose one open half-interval instead. -/
private theorem rising (w : Table) (a : ℕ) (hxy : x < y) (hk : y ≤ k) :
    extend k w a x y =
      let F := ∑ d ∈ range (k + 1), w x y d
      if a < x then F - w x y x
      else if a = x then high k (w x y) x
      else if a < y then F - w x y a
      else if a = y then ∑ d ∈ range y, w x y d
      else F - w x y y := by
  have one (m : ℕ) (hm : m ≤ k) (hg : ∀ d, gap a x y d ↔ m ≠ d) :
      extend k w a x y = (∑ d ∈ range (k + 1), w x y d) - w x y m := by
    rw [eq_sub_iff_add_eq, extend, ← sum_ite_eq_of_mem (range (k + 1)) m (w x y)
      (mem_range.mpr (by omega)), ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases hh : m = d <;> simp [hg, hh]
  dsimp only
  split_ifs
  · exact one x (by omega) (by intro; unfold gap; omega)
  · rw [extend, high, ← sum_range_add_sum_Ico _ (by omega : x + 1 ≤ k + 1)]
    rw [sum_eq_zero (s := range (x + 1)), zero_add]
    · apply sum_congr rfl
      intro d hd
      have := mem_Ico.mp hd
      exact if_pos (by unfold gap; omega)
    · intro d hd
      have := mem_range.mp hd
      exact if_neg (by unfold gap; omega)
  · exact one a (by omega) (by intro; unfold gap; omega)
  · rw [extend, ← sum_range_add_sum_Ico _ (by omega : y ≤ k + 1)]
    rw [sum_eq_zero (s := Ico y (k + 1)), add_zero]
    · apply sum_congr rfl
      intro d hd
      have := mem_range.mp hd
      exact if_pos (by unfold gap; omega)
    · intro d hd
      have := mem_Ico.mp hd
      exact if_neg (by unfold gap; omega)
  · exact one y hk (by intro; unfold gap; omega)

private theorem flat (w : Table) (hab : a ≤ b) (hb : b ≤ k) :
    extend k w a b b = if a < b then ∑ d ∈ range b, w b b d else 0 := by
  rw [extend, ← sum_range_add_sum_Ico _ (by omega : b ≤ k + 1)]
  rw [sum_eq_zero (s := Ico b (k + 1)), add_zero]
  · split
    · apply sum_congr rfl
      intro d hd
      have := mem_range.mp hd
      exact if_pos (by unfold gap; omega)
    · apply sum_eq_zero
      intro d hd
      exact if_neg (by unfold gap; omega)
  · intro d hd
    have := mem_Ico.mp hd
    exact if_neg (by unfold gap; omega)

section Sums

variable (v : State k) (hxy : x < y) (hk : y ≤ k)

include hxy hk

private theorem slice_lo :
    (∑ d ∈ range x, read v x y d) =
      x * (p v (k - y) - Q v x) + high k (t v) (k - x) := by
  have he (d) (hd : d ∈ range x) :
      read v x y d = (p v (k - y) - Q v x) + t v (k - d) := by
    have := mem_range.mp hd
    simp [read, pair, show ¬ y < d by omega, show d < y by omega,
      show ¬ k - x < k - y by omega, show k - x ≠ k - y by omega,
      show k - x < k - d by omega, Nat.sub_sub_self (by omega : x ≤ k)]
    ring
  rw [sum_congr rfl he, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    range_eq_Ico, sum_Ico_reflect (t v) 0 (by omega : x ≤ k + 1), Nat.sub_zero,
    show k + 1 - x = k - x + 1 by omega]
  rfl

private theorem slice_x : read v x y x = p v (k - y) + r v x := by
  simp [read, pair, not_lt.mpr hxy.le, hxy, show ¬ k - x < k - y by omega,
    show k - x ≠ k - y by omega, Nat.sub_sub_self (by omega : x ≤ k)]

private theorem slice_mid {d} (hd : x < d) (hd' : d < y) :
    read v x y d = p v (k - y) + q v (k - d) := by
  simp [read, pair, not_lt.mpr hd'.le, hd', show ¬ k - x < k - y by omega,
    show k - x ≠ k - y by omega, show ¬ k - x < k - d by omega,
    show k - x ≠ k - d by omega]

private theorem slice_before :
    (∑ d ∈ range y, read v x y d) =
      f v x + (y * p v (k - y) + back k (q v) (y - 1)) := by
  have he (d) (hd : d ∈ Ico (x + 1) y) :
      read v x y d = p v (k - y) + q v (k - d) := by
    have := mem_Ico.mp hd
    exact slice_mid v hxy hk (by omega) (by omega)
  have hs : (∑ d ∈ Ico (x + 1) y, q v (k - d)) =
      back k (q v) (y - 1) - back k (q v) x := by
    rw [eq_sub_iff_add_eq, add_comm]
    unfold back
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y)]
    exact sum_Ico_consecutive _ (by omega) hxy
  rw [← sum_range_add_sum_Ico _ hxy, sum_range_succ, slice_lo v hxy hk, slice_x v hxy hk,
    sum_congr rfl he, sum_add_distrib, hs, sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hxy, Nat.cast_succ]
  unfold f
  ring

private theorem slice_all :
    (∑ d ∈ range (k + 1), read v x y d) = f v x + g v y + A v y := by
  have he (d) (hd : d ∈ Ico (y + 1) (k + 1)) : read v x y d = s v y + t v d := by
    have := mem_Ico.mp hd
    simp [read, pair, hxy, show y < d by omega]
  have hy : read v x y y = A v y := by simp [read, hxy]
  rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hk), sum_range_succ, hy, slice_before v hxy hk,
    sum_congr rfl he, sum_add_distrib, sum_const, Nat.card_Ico, Nat.add_sub_add_right,
    nsmul_eq_mul, Nat.cast_sub hk]
  unfold g high
  ring

private theorem slice_after :
    high k (read v x y) x = twin (advance v) x y := by
  have he := sum_range_add_sum_Ico (read v x y) (by omega : x + 1 ≤ k + 1)
  rw [sum_range_succ, slice_lo v hxy hk, slice_x v hxy hk, slice_all v hxy hk] at he
  rw [next_twin v hxy hk, high]
  unfold f at he
  linear_combination he

end Sums

/-- One smaller update implements an actual right extension. -/
theorem update (v : State k) (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) :
    extend k (read v) a b c = read (step k v) a b c := by
  change _ = read (advance v) a b c
  refine enough (extend_reflected (read_reflected v)) (read_reflected _) ?_ ?_ ha hb hc
  · intro z i j _ hij hj
    rw [read, if_pos hij, pair, rising _ z hij hj, slice_all v hij hj]
    dsimp only
    have hj' : 0 < j := by omega
    split_ifs
    · rw [slice_x v hij hj, next_s v (by omega) (by omega), next_t v hj' hj]
      ring
    · exact slice_after v hij hj
    · rw [slice_mid v hij hj (by omega) (by omega), next_p v (by omega), next_t v hj' hj,
        next_Q v (by omega) (by omega)]
      ring
    · rw [slice_before v hij hj, next_p v (by omega), next_r v hj' hj]
      ring
    · have h : read v i j j = A v j := by simp [read, hij]
      rw [h, next_p v (by omega), next_q v hj' (by omega)]
      ring
  · intro z i hzi hi
    rw [flat _ hzi hi, read, if_neg (lt_irrefl _), if_neg (lt_irrefl _),
      if_neg (not_lt.mpr hzi)]
    split
    · have he (d) (hd : d ∈ range i) :
          read v i i d = twin v (k - i) (k - d) := by
        have ht := mem_range.mp hd
        simp [read, pair, ht, not_lt.mpr ht.le]
      rw [next_A v (by omega) hi, sum_congr rfl he, range_eq_Ico,
        sum_Ico_reflect (twin v (k - i)) 0 (by omega : i ≤ k + 1),
        show k + 1 - i = k - i + 1 by omega, Nat.sub_zero]
      rfl
    · rfl

/-- All one-letter continuations. -/
def start (k : ℕ) : State k
  | .inl (i, _) => if i = 1 then k else 0
  | .inr (i, j) =>
    match i.val with
    | 0 => k
    | 1 => 1
    | _ => j.val + 1

private theorem start_r (hx : x < k) : r (start k) x = (k : ℤ) - x := by
  have hq : Q (start k) = 0 := by
    funext j
    simp [Q, narrow, start]
  simp [r, hq, P, wide, hx, start, high]

private theorem start_twin (hxy : x < y) (hy : y ≤ k) :
    twin (start k) x y = (k : ℤ) - x := by
  have hq : Q (start k) = 0 := by
    funext j
    simp [Q, narrow, start]
  simp [twin, hq, t, P, wide, show y - 1 < k by omega, show k - y < k by omega,
    start, back]

theorem first (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) :
    extend k (fun _ _ _ => 1) a b c = read (start k) a b c := by
  refine enough (extend_reflected (w := fun _ _ _ => 1) (by unfold reflected; intros; rfl))
    (read_reflected _) ?_ ?_ ha hb hc
  · intro z i j hz hij hj
    rw [rising _ z hij hj, read, if_pos hij, pair]
    have ht : t (start k) j = k := by simp [t, wide, show j - 1 < k by omega, start]
    have hp : p (start k) = 0 := by funext l; simp [p, narrow, start]
    have hq : Q (start k) = 0 := by funext l; simp [Q, narrow, start]
    have hs : s (start k) = 0 := by funext l; simp [s, narrow, start]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_succ, ht, hp,
      hs, hq, Pi.zero_apply, zero_add, sub_zero, add_sub_cancel_right]
    split_ifs
    · rfl
    · simp [high, Nat.card_Ico, Nat.cast_sub (by omega : i ≤ k), start_twin hij hj]
    · rfl
    · rw [start_r (by omega), Nat.cast_sub hj]
      ring
    · simp [q, narrow, show 0 < j by omega, show j < k by omega, start]
  · intro z i hzi hi
    rw [flat _ hzi hi, read, if_neg (lt_irrefl _), if_neg (lt_irrefl _),
      if_neg (not_lt.mpr hzi)]
    split
    · simp [A, wide, show i - 1 < k by omega, start, Nat.cast_sub (by omega : 1 ≤ i)]
    · rfl

/-! ## The literal word count -/

def legal {u : ℕ} (a b c : Fin u) : List (Fin u) → Prop
  | [] => True
  | d :: rest => gap a b c d ∧ legal b c d rest

def valid {n u : ℕ} (w : Fin (n + 3) → Fin u) :=
  legal (w 0) (w (Fin.succ 0)) (w (Fin.succ (Fin.succ 0)))
    (List.ofFn fun i : Fin n => w i.succ.succ.succ)

def wordCount (k n : ℕ) : ℤ :=
  Nat.card {w : Fin (n + 3) → Fin (k + 1) // valid w}

private theorem sum_letters (k n : ℕ) (u : (Fin (n + 1) → Fin (k + 1)) → ℤ) :
    (∑ w, u w) = ∑ a, ∑ w, u (Fin.cons a w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (k + 1))) u,
    Fintype.sum_prod_type]
  rfl

private def ways (k : ℕ) : ℕ → Table
  | 0 => fun _ _ _ => 1
  | n + 1 => extend k (ways k n)

private theorem ways_eq (n : ℕ) (a b c : Fin (k + 1)) :
    ways k n a b c =
      ∑ w : Fin n → Fin (k + 1), if legal a b c (List.ofFn w) then 1 else 0 := by
  induction n generalizing a b c with
  | zero => simp [ways, legal]
  | succ n ih =>
    rw [ways, extend, sum_letters, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro d _
    by_cases hgap : gap a b c d
    · simpa [legal, hgap] using ih b c d
    · simp [legal, hgap]

private theorem read_power (n : ℕ) (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) :
    read ((step k ^ n) (start k)) a b c = ways k (n + 1) a b c := by
  induction n generalizing a b c with
  | zero => rw [pow_zero, Module.End.one_apply, ← first ha hb hc]; rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← update _ ha hb hc, ways]
    unfold extend
    apply sum_congr rfl
    intro d hd
    rw [ih hb hc (Nat.le_of_lt_succ (mem_range.mp hd))]

def total (k : ℕ) : State k →ₗ[ℤ] ℤ :=
  linearize (fun v => ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1), read v a b c)
    (by intro v w; simp only [read_add, sum_add_distrib])

theorem count_eq (k n : ℕ) :
    wordCount k (n + 1) = total k ((step k ^ n) (start k)) := by
  unfold wordCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole, sum_letters]
  simp_rw [sum_letters k (n + 1 + 1), sum_letters k (n + 1)]
  change _ = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1),
    read ((step k ^ n) (start k)) a b c
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  rw [read_power n (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt), ways_eq]
  simp only [valid, Fin.cons_zero, Fin.cons_succ]

/-! ## No zero characteristic root

If the next state vanishes, the equations for f and h imply that each
P(z) is the mean of its predecessors. The last is zero, so they all
vanish. The other coordinates then follow by differencing tail sums.
-/

private theorem eq_zero_of_high (w : ℕ → ℤ) (hw : ∀ i < k, high k w i = 0)
    (hi : 0 < x) (hx : x ≤ k) : w x = 0 := by
  have h₁ := hw (x - 1) (by omega)
  have h₂ : high k w x = 0 := by
    rcases hx.eq_or_lt with h | h
    · simp [high, h]
    · exact hw x h
  unfold high at *
  rw [Nat.sub_add_cancel hi, sum_eq_sum_Ico_succ_bot (by omega : x < k + 1), h₂,
    add_zero] at h₁
  exact h₁

private theorem h_as_sums (v : State k) (hx : x ≤ k) :
    h v (k - x) = high k (t v) (k - x) -
      ((k : ℤ) - x) * (∑ i ∈ range x, P v i) - x * back k (Q v) (k - x) := by
  unfold h high twin
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    sum_Ico_reflect (P v) (k - x + 1) (le_refl (k + 1)),
    show k + 1 - (k - x + 1) = x by omega, Nat.sub_self, ← range_eq_Ico,
    sum_const, Nat.card_Ico, show k + 1 - (k - x + 1) = x by omega, nsmul_eq_mul,
    Nat.cast_sub hx]

private theorem back_as_high (v : State k) (hi : 0 < x) (hx : x ≤ k) :
    back k (Q v) (k - x) = Q v x + high k (Q v) x := by
  unfold back high
  rw [sum_Ico_reflect (Q v) 1 (by omega : k - x + 1 ≤ k + 1),
    show k + 1 - (k - x + 1) = x by omega, Nat.add_sub_cancel,
    ← add_zero (∑ j ∈ Ico x k, Q v j), ← show Q v k = 0 by simp [Q, narrow],
    ← sum_Ico_succ_top hx, sum_eq_sum_Ico_succ_bot (by omega : x < k + 1)]

private theorem means (v : State k) (hr : ∀ i < k, r v i = 0) (hh : ∀ i < k, h v i = 0)
    (ht : ∀ i, 0 < i → i < k → high k (t v) (k - i) = i * Q v i)
    (hi : 0 < x) (hx : x < k) : (∑ i ∈ range x, P v i) = x * P v x := by
  have he := hh (k - x) (by omega)
  rw [h_as_sums v hx.le, back_as_high v hi hx.le, ht x hi hx] at he
  have he' := hr x hx
  unfold r at he'
  apply mul_left_cancel₀ (show (k : ℤ) - x ≠ 0 by omega)
  linear_combination -(he + (x : ℤ) * he')

private theorem zero_P (v : State k) (hk : 0 < k) (hr : ∀ i < k, r v i = 0)
    (hh : ∀ i < k, h v i = 0) (ht : ∀ i, 0 < i → i < k → high k (t v) (k - i) = i * Q v i) :
    ∀ i < k, P v i = 0 := by
  have flatP (i) (hi : i < k) : P v i = P v 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h₀ : i = 0
      · rw [h₀]
      have e := means v hr hh ht (by omega : 0 < i) hi
      rw [sum_congr rfl (fun j hj => ih j (mem_range.mp hj) (by have := mem_range.mp hj; omega)),
        sum_const, card_range, nsmul_eq_mul] at e
      exact mul_left_cancel₀ (by omega : (i : ℤ) ≠ 0) e.symm
  have e := hr (k - 1) (by omega)
  rw [r, flatP _ (by omega), high, Nat.sub_add_cancel hk, Nat.cast_sub hk] at e
  simp [Q, narrow] at e
  exact fun i hi => (flatP i hi).trans e

private theorem vanish (v : State k) (hk : 0 < k) (hz : advance v = 0) : v = 0 := by
  have hc : r v 0 = 0 := by
    have e := next_P v hk
    rw [hz] at e
    simpa [P, wide, p, narrow] using e.symm
  have hp (x) (hx : x < k) : p v x = 0 := by
    have e := next_P v hx
    rw [hz, hc] at e
    simpa [P, wide] using e.symm
  have hq (x) (hx : 0 < x) (hx' : x < k) : q v x = 0 := by
    have e := next_Q v hx hx'
    rw [hz, hc] at e
    simpa [Q, narrow] using e.symm
  have hf (x) (hx : x < k) : f v x = 0 := by
    have e := next_p v hx
    rw [hz, hc] at e
    simpa [p, narrow] using e.symm
  have hr (x) (hx : x < k) : r v x = 0 := by
    by_cases h₀ : x = 0
    · rwa [h₀]
    have e := next_s v (Nat.pos_of_ne_zero h₀) hx
    rw [hz, hf _ hx] at e
    simpa [s, narrow] using e.symm
  have hh (x) (hx : x < k) : h v x = 0 := by
    have e := next_A v (by omega : 0 < k - x) (by omega)
    rw [hz, Nat.sub_sub_self hx.le] at e
    simpa [A, wide] using e.symm
  have ht (x) (hi : 0 < x) (hx : x < k) : high k (t v) (k - x) = x * Q v x := by
    have hq' : back k (q v) x = 0 := by
      apply sum_eq_zero
      intro i hi'
      have := mem_Ico.mp hi'
      exact hq _ (by omega) (by omega)
    have e := hf x hx
    rw [f, hr x hx, hq'] at e
    omega
  have hP := zero_P v hk hr hh ht
  have hQ (x) (hi : 0 < x) (hx : x ≤ k) : Q v x = 0 := by
    apply eq_zero_of_high (k := k) _ _ hi hx
    intro i hi'
    simpa [r, hP i hi'] using hr i hi'
  have ht' (y) (hy : 0 < y) (hy' : y ≤ k) : t v y = 0 := by
    apply eq_zero_of_high (k := k) _ _ hy hy'
    intro i hi
    have e := hh i hi
    unfold h high at e
    have htwin (j) (hj : j ∈ Ico (i + 1) (k + 1)) : twin v i j = t v j := by
      have := mem_Ico.mp hj
      have hb : back k (Q v) i = 0 := by
        apply sum_eq_zero
        intro d hd
        have := mem_Ico.mp hd
        exact hQ _ (by omega) (by omega)
      simp [twin, hb, hP (k - j) (by omega)]
    rwa [sum_congr rfl htwin] at e
  have hg (y) (hy : 0 < y) (hy' : y ≤ k) : g v y = 0 := by
    rcases hy'.eq_or_lt with hl | hl
    · subst y
      have hb : back k (q v) (k - 1) = 0 := by
        apply sum_eq_zero
        intro i hi
        have := mem_Ico.mp hi
        exact hq _ (by omega) (by omega)
      simp [g, hb, high, hp 0 hk]
    have e := next_q v hy hl
    rw [hz, hc] at e
    simpa [q, narrow] using e.symm
  have hs (y) (hy : 0 < y) (hy' : y < k) : s v y = 0 := by
    have hb : back k (q v) (y - 1) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_Ico.mp hi
      exact hq _ (by omega) (by omega)
    have hd : high k (t v) y = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_Ico.mp hi
      exact ht' i (by omega) (by omega)
    have e := hg y hy hy'.le
    simpa [g, hb, hd, hp (k - y) (by omega), show (k : ℤ) - y ≠ 0 by omega] using e
  have hA (y) (hy : 0 < y) (hy' : y ≤ k) : A v y = 0 := by
    have e := next_t v hy hy'
    rw [hz, hg y hy hy', hp _ (by omega)] at e
    simpa [t, wide] using e.symm
  funext z
  rcases z with ⟨i, j⟩ | ⟨i, j⟩
  · have hj : j.val + 1 < k := by omega
    have hj' : 0 < j.val + 1 := Nat.zero_lt_succ _
    fin_cases i
    · simpa [p, narrow, hj, hj'] using hp _ hj
    · simpa [q, narrow, hj, hj'] using hq _ hj' hj
    · simpa [s, narrow, hj, hj'] using hs _ hj' hj
    · simpa [Q, narrow, hj, hj'] using hQ _ hj' hj.le
  · have hj : j.val + 1 ≤ k := by omega
    have hj' : 0 < j.val + 1 := Nat.zero_lt_succ _
    fin_cases i
    · simpa [t, wide] using ht' _ hj' hj
    · simpa [P, wide] using hP _ j.isLt
    · simpa [A, wide] using hA _ hj' hj

def characteristic (k : ℕ) : ℤ[X] := (step k).charpoly

theorem order (hk : 0 < k) : (characteristic k).Monic ∧
    (characteristic k).natDegree = 7 * k - 4 ∧ (characteristic k).eval 0 ≠ 0 := by
  refine ⟨LinearMap.charpoly_monic _, ?_, ?_⟩
  · simp [characteristic, LinearMap.charpoly_natDegree, State, Slot]
    omega
  · rw [characteristic, LinearMap.eval_charpoly, map_zero, zero_sub]
    intro he
    have hn := LinearMap.bot_lt_ker_of_det_eq_zero he
    obtain ⟨v, hv, hz⟩ := SetLike.exists_of_lt hn
    rw [LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero] at hv
    exact hz (show v = 0 from vanish v hk hv)

/-- The asserted order, with a nonzero last coefficient, for every
    alphabet. The summation starts at column index n+1 as in A250387. -/
theorem hardin (hk : 0 < k) : (characteristic k).Monic ∧
    (characteristic k).natDegree = 7 * k - 4 ∧ (characteristic k).eval 0 ≠ 0 ∧
    ∀ n : ℕ, ∑ i ∈ range (7 * k - 4 + 1),
      (characteristic k).coeff i * wordCount k (n + i + 1) = 0 := by
  refine ⟨(order hk).1, (order hk).2.1, (order hk).2.2, fun n => ?_⟩
  have e : aeval (step k) (characteristic k) = 0 := LinearMap.aeval_self_charpoly _
  rw [aeval_eq_sum_range, (order hk).2.1] at e
  have he := congrArg (total k) (DFunLike.congr_fun e ((step k ^ n) (start k)))
  rw [LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul, count_eq, Nat.add_comm n i, pow_add,
    Module.End.mul_apply]

/-! ## Rows by order-preserving relabeling

The support decomposition adapts MedianWalk.row from the companion
A250140 proof. Only the local predicate and the word length change.
-/

variable {u l : ℕ}

private theorem gap_rename (e : Fin l ↪o Fin u) (a b c d : Fin l) :
    gap (e a) (e b) (e c) (e d) ↔ gap a b c d := by
  have he : Monotone (@Fin.val u) := fun _ _ h => h
  have hl : Monotone (@Fin.val l) := fun _ _ h => h
  unfold gap
  simp only [← he.map_max, ← he.map_min, ← hl.map_max, ← hl.map_min,
    ← e.monotone.map_max, ← e.monotone.map_min, ne_eq, Fin.val_inj, e.injective.eq_iff]

private theorem legal_rename (e : Fin l ↪o Fin u) (a b c : Fin l) (w : List (Fin l)) :
    legal (e a) (e b) (e c) (w.map e) ↔ legal a b c w := by
  induction w generalizing a b c with
  | nil => simp [legal]
  | cons d w ih => simp [legal, gap_rename, ih]

private theorem valid_rename (e : Fin l ↪o Fin u) (w : Fin (n + 3) → Fin l) :
    valid (e ∘ w) ↔ valid w := by
  have he := legal_rename e (w 0) (w (Fin.succ 0)) (w (Fin.succ (Fin.succ 0)))
    (List.ofFn fun i : Fin n => w i.succ.succ.succ)
  rw [List.map_ofFn] at he
  exact he

def packed (n d : ℕ) : ℕ :=
  #{x : Fin (n + 3) → Fin d | valid x ∧ Function.Surjective x}

private theorem same_support (s : Finset (Fin u)) (n : ℕ) :
    #{x : Fin (n + 3) → Fin u | valid x ∧ univ.image x = s} = packed n s.card := by
  let e := s.orderEmbOfFin rfl
  have h (i) : e i ∈ s := s.orderEmbOfFin_mem rfl i
  symm
  refine card_bij (fun x _ => e ∘ x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hv, hs⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, (valid_rename e x).mpr hv, ?_⟩
    ext y
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact h _
    · intro hy
      obtain ⟨j, rfl⟩ : y ∈ Set.range e := by
        rw [show Set.range e = ↑s from s.range_orderEmbOfFin rfl]
        exact hy
      obtain ⟨i, hi⟩ := hs j
      exact ⟨i, congrArg e hi⟩
  · intro x _ y _ hxy
    exact funext fun i => e.injective (congrFun hxy i)
  · intro y hy
    obtain ⟨hv, hs⟩ := (mem_filter.mp hy).2
    have hx (i) : ∃ j, e j = y i := by
      change y i ∈ Set.range e
      rw [show Set.range e = ↑s from s.range_orderEmbOfFin rfl, ← hs]
      exact mem_image_of_mem y (mem_univ i)
    choose x he using hx
    have heq : e ∘ x = y := funext he
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, (valid_rename e x).mp (heq.symm ▸ hv), ?_⟩, heq⟩
    intro j
    obtain ⟨i, _, hi⟩ := mem_image.mp (show e j ∈ univ.image y by rw [hs]; exact h j)
    exact ⟨i, e.injective ((he i).trans hi)⟩

/-- The row expansion in the binomial basis. -/
theorem row (k n : ℕ) :
    wordCount k n = ((∑ d ∈ range (n + 4), (k + 1).choose d * packed n d : ℕ) : ℤ) := by
  unfold wordCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones]
  congr 1
  let V : Finset (Fin (n + 3) → Fin (k + 1)) := univ.filter valid
  have small (x : Fin (n + 3) → Fin (k + 1)) (_ : x ∈ V) :
      (univ.image x).card ∈ range (n + 4) := by
    have h := card_image_le (f := x) (s := univ)
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using h) :
      (univ.image x).card < n + 4)
  rw [← sum_fiberwise_of_maps_to (s := V) (t := range (n + 4))
    (g := fun x => (univ.image x).card) small]
  apply sum_congr rfl
  intro d _
  have sizes (x : Fin (n + 3) → Fin (k + 1))
      (hx : x ∈ V.filter (fun x => (univ.image x).card = d)) :
      univ.image x ∈ powersetCard d univ := by
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
  rw [← sum_fiberwise_of_maps_to (s := V.filter (fun x => (univ.image x).card = d))
    (t := powersetCard d univ) (g := fun x => univ.image x) sizes]
  calc
    _ = ∑ _s ∈ powersetCard d (univ : Finset (Fin (k + 1))), packed n d := by
      apply sum_congr rfl
      intro s hs
      have eq := (mem_powersetCard.mp hs).2
      have red (x : Fin (n + 3) → Fin (k + 1)) :
          (valid x ∧ (univ.image x).card = d) ∧ univ.image x = s ↔
            valid x ∧ univ.image x = s :=
        ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ eq⟩, h.2⟩⟩
      simp only [V, filter_filter, red, sum_const, smul_eq_mul, mul_one, same_support, eq]
    _ = _ := by simp [card_powersetCard]

private theorem increasing (a b c : Fin u) (w : List (Fin u)) (hab : a < b) (hbc : b < c)
    (hw : (c :: w).IsChain (· < ·)) : legal a b c w := by
  induction w generalizing a b c with
  | nil => trivial
  | cons d w ih =>
    rw [List.isChain_cons_cons] at hw
    exact ⟨by have := hw.1; unfold gap; omega, ih b c d hbc hw.1 hw.2⟩

/-- The strictly increasing permutation gives degree exactly n+3. -/
theorem top_pos (n : ℕ) : 0 < packed n (n + 3) := by
  refine card_pos.mpr ⟨id, mem_filter.mpr ⟨mem_univ _, ?_, Function.surjective_id⟩⟩
  unfold valid
  apply increasing
  · exact Nat.zero_lt_succ _
  · exact Nat.lt_succ_self _
  · have he : (Fin.succ (Fin.succ (0 : Fin (n + 1)))) ::
        (List.ofFn fun i : Fin n => i.succ.succ.succ) =
        List.ofFn (fun i : Fin (n + 1) => i.succ.succ) := by
      rw [List.ofFn_succ]
    simp only [id, he, List.isChain_ofFn]
    exact fun _ _ => Nat.lt_succ_self _

/-- At k=1 the smaller order-one recurrence also holds. -/
theorem binary (n : ℕ) : wordCount 1 (n + 1) = 6 := by
  have hs : step 1 (start 1) = start 1 := by
    change advance (start 1) = start 1
    funext i
    rcases i with ⟨j, z⟩ | ⟨j, z⟩
    · exact Fin.elim0 z
    · fin_cases j <;> fin_cases z <;> decide +kernel
  have hpow : (step 1 ^ n) (start 1) = start 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, hs]
  rw [count_eq, hpow]
  decide +kernel

end MiddleGap
