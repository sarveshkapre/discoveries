import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The exact support of Mathar's q-circulant triangle (A283797)

We use left shifts, so a column has stride q and the diagonal has stride
q+1. Negating the shift gives the convention for right shifts. A fixed
shift works precisely when both stride gcds divide the desired weight.
The same initial interval of ones works whenever they do.
-/

namespace CyclicLines

open Finset

variable {n : ℕ} [NeZero n]

abbrev Mat (n : ℕ) := ZMod n → ZMod n → Bool

def ones (x : ZMod n → Bool) := ∑ i, (x i).toNat

def rotated (f : ZMod n → Bool) (q : ℕ) : Mat n :=
  fun i j => f (j + q * i)

def balanced (M : Mat n) (k : ℕ) : Prop :=
  (∀ i, ones (M i) = k) ∧ (∀ j, ones (fun i => M i j) = k) ∧ ones (fun i => M i i) = k

/-- Matrices are counted once even if the shift is not unique. -/
noncomputable def count (n k : ℕ) [NeZero n] : ℕ :=
  Nat.card {M : Mat n // balanced M k ∧
    ∃ q < n, ∃ f : ZMod n → Bool, M = rotated f q}

/-- Sum the indices of the ones before and after a translation by u.
The change in this sum must vanish in the cyclic group. -/
lemma periodic (x : ZMod n → Bool) (u : ZMod n) (h : ∀ i, x (i + u) = x i) :
    (ones x : ZMod n) * u = 0 := by
  have e := Equiv.sum_comp (Equiv.addRight u) (fun i : ZMod n => ((x i).toNat : ZMod n) * i)
  simp only [Equiv.coe_addRight, h, mul_add, sum_add_distrib, ← sum_mul] at e
  unfold ones
  rw [Nat.cast_sum]
  exact add_left_cancel (e.trans (add_zero _).symm)

lemma line_divisor (f : ZMod n → Bool) (r : ℕ) (a : ZMod n) :
    n.gcd r ∣ ones (fun i => f (a + (r : ZMod n) * i)) := by
  let d := n.gcd r
  let h := n / d
  have dh : d * h = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n r)
  have hp : 0 < h := Nat.pos_of_ne_zero (fun e => by
    apply NeZero.ne n
    rw [← dh, e, mul_zero])
  have z : (r : ZMod n) * h = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact dh ▸ Nat.mul_dvd_mul_right (show d ∣ r from Nat.gcd_dvd_right ..) h
  have e := periodic (fun i => f (a + (r : ZMod n) * i)) h (by simp [mul_add, z])
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at e
  exact Nat.dvd_of_mul_dvd_mul_right hp (by rw [dh]; exact e)

/-- A block of k ones followed by zeros. -/
def segment (k : ℕ) (i : ZMod n) : Bool := decide (i.val < k)

/-- Crossing the cut at zero contributes exactly n when subtracting k. -/
lemma wrap {k : ℕ} (hk : k ≤ n) (x : ZMod n) :
    x.val + n * (segment k x).toNat = (x - k).val + k := by
  by_cases h : x.val < k
  · have e : ((x.val + n - k : ℕ) : ZMod n) = x - k := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    rw [← e, ZMod.val_natCast_of_lt (by omega)]
    simp [segment, h]
    omega
  · have e := ZMod.val_natCast_of_lt (show k < n by have := x.val_lt; omega)
    rw [ZMod.val_sub (by omega), e]
    simp [segment, h]
    omega

/-- If the stride gcd divides k, the same segment gives weight k
on every translated line, including lines with repetitions. -/
theorem segment_line {k : ℕ} (hk : k ≤ n) (r : ℕ) (hr : n.gcd r ∣ k)
    (a : ZMod n) : ones (fun i : ZMod n => segment k (a + (r : ZMod n) * i)) = k := by
  obtain ⟨u, hu⟩ : ∃ u : ZMod n, (r : ZMod n) * u = k := by
    obtain ⟨c, hc⟩ := hr
    refine ⟨(r : ZMod n)⁻¹ * c, ?_⟩
    rw [← mul_assoc, ZMod.mul_inv_eq_gcd, ZMod.val_natCast, ← Nat.gcd_rec, ← Nat.cast_mul, hc]
  have perm : (∑ i : ZMod n, (a + (r : ZMod n) * i - (k : ZMod n)).val) =
      ∑ i : ZMod n, (a + (r : ZMod n) * i).val := by
    apply Fintype.sum_equiv (Equiv.subRight u)
    intro i
    change _ = (a + (r : ZMod n) * (i - u)).val
    rw [mul_sub, hu, ← add_sub_assoc]
  have h := sum_congr (s₁ := univ) rfl (fun i _ => wrap hk (a + (r : ZMod n) * i))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, perm,
    sum_const, card_univ, ZMod.card, smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos n) (Nat.add_left_cancel h)

/-- Feasibility for an arbitrary prescribed shift, with all row, column
and diagonal conditions imposed at once. -/
theorem fixed_shift {k q : ℕ} :
    (∃ f : ZMod n → Bool, balanced (rotated f q) k) ↔
      k ≤ n ∧ n.gcd q ∣ k ∧ n.gcd (q + 1) ∣ k := by
  constructor
  · rintro ⟨f, hr, hc, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hr 0, ones]
      have bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
      simpa [ZMod.card] using sum_le_sum (s := univ) (f := fun i => (rotated f q 0 i).toNat)
        (g := fun _ => 1) fun i _ => bound _
    · rw [← hc 0]
      exact line_divisor f q 0
    · rw [← ht]
      convert line_divisor f (q + 1) 0 using 2
      funext i
      unfold rotated
      push_cast
      ring_nf
  · rintro ⟨hk, hc, ht⟩
    refine ⟨segment k, fun i => ?_, fun j => segment_line hk q hc j, ?_⟩
    · unfold rotated
      simpa [add_comm] using segment_line hk 1 (by simp) ((q : ZMod n) * i)
    · convert segment_line hk (q + 1) ht 0 using 2
      funext i
      unfold rotated
      push_cast
      ring_nf

/-- Complete support for positive dimensions. The anti-circulant
construction (one step to the left) realizes every permitted value. -/
theorem support {k : ℕ} : 0 < count n k ↔ k ≤ n ∧ n.gcd 2 ∣ k := by
  rw [count, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨M, hb, q, _, f, rfl⟩⟩, _⟩
    obtain ⟨hk, hc, ht⟩ := (fixed_shift (n := n) (q := q)).mp ⟨f, hb⟩
    have ha := Nat.gcd_dvd_left n 2
    have hd := Nat.gcd_dvd_right n 2
    refine ⟨hk, ?_⟩
    by_cases h : 2 ∣ q
    · exact dvd_trans (Nat.dvd_gcd ha (dvd_trans hd h)) hc
    · exact dvd_trans (Nat.dvd_gcd ha (dvd_trans hd (by omega : 2 ∣ q + 1))) ht
  · rintro ⟨hk, hd⟩
    obtain ⟨f, hf⟩ := (fixed_shift (n := n) (k := k) (q := 1)).mpr ⟨hk, by simp, hd⟩
    refine ⟨⟨⟨rotated f 1, hf, 1 % n, Nat.mod_lt _ (NeZero.pos n), f, ?_⟩⟩, inferInstance⟩
    have e : ((1 % n : ℕ) : ZMod n) = 1 := by
      rw [← ZMod.val_natCast n 1, ZMod.natCast_zmod_val, Nat.cast_one]
    unfold rotated
    rw [e, Nat.cast_one]

/-- Include Mathar's initial row for the empty matrix. -/
noncomputable def triangle : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => count (n + 1) k

/-- Mathar's even-order, odd-weight prediction. -/
theorem parity {n k : ℕ} (hn : Even n) (hk : Odd k) : triangle n k = 0 := by
  cases n with
  | zero => simp [triangle, show k ≠ 0 by obtain ⟨x, hx⟩ := hk; omega]
  | succ n =>
    rw [triangle]
    by_contra! h
    have hd := (support.mp (Nat.pos_of_ne_zero h)).2
    have e : 2 ∣ n + 1 := even_iff_two_dvd.mp hn
    have := dvd_trans (Nat.dvd_gcd e (dvd_refl 2)) hd
    obtain ⟨x, hx⟩ := hk
    omega

end CyclicLines
