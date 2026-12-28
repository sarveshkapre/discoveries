import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First occurrence of each minimum Fibonacci seed sum

Charles R. Greathouse IV's A246399 and Allan C. Wechsler's A249783.
We allow zero in either seed and include both seeds among the terms.
-/

open Nat

namespace LeastSeed

def walk (u v : ℕ) : ℕ → ℕ
  | 0 => u
  | 1 => v
  | i + 2 => walk u v i + walk u v (i + 1)

def cost (x m : ℕ) : Prop := ∃ u v i, walk u v i = x ∧ u + v = m

/-- The minimum in A249783. -/
def Optimal (x m : ℕ) : Prop := cost x m ∧ ∀ c, cost x c → m ≤ c

/-- The minimum in A246399. -/
def First (m x : ℕ) : Prop := Optimal x m ∧ ∀ y, Optimal y m → x ≤ y

private def value (t u v : ℕ) := u * fib t + v * fib (t + 1)

private theorem shift (t u v : ℕ) : value (t + 1) u v = value t v (u + v) := by
  unfold value
  rw [fib_add_two]
  ring

private theorem linear (u v t : ℕ) : walk u v (t + 1) = value t u v := by
  induction t using Nat.twoStepInduction with
  | zero => simp [walk, value]
  | one => simp [walk, value]
  | more t ih jh =>
    rw [show t + 2 + 1 = t + 1 + 2 by omega, walk, ih, jh, shift, shift]
    unfold value
    rw [fib_add_two]
    ring

private theorem possible (t u v : ℕ) : cost (value t u v) (u + v) :=
  ⟨u, v, t + 1, linear u v t, rfl⟩

private theorem reduced {x m : ℕ} (h : cost x m) :
    ∃ t u v, 2 ≤ t ∧ value t u v = x ∧ u + v ≤ m := by
  obtain ⟨u, v, i, rfl, rfl⟩ := h
  match i with
  | 0 => exact ⟨2, u, 0, le_rfl, by simp [walk, value], by omega⟩
  | 1 => exact ⟨2, v, 0, le_rfl, by simp [walk, value], by omega⟩
  | 2 => exact ⟨2, u + v, 0, le_rfl, by simp [walk, value], by omega⟩
  | t + 3 => exact ⟨t + 2, u, v, by omega, (linear u v _).symm, le_rfl⟩

/-- At a fixed scale the first coefficient can change only by
multiples of the larger Fibonacci number. -/
private theorem minimal_left {t u v a b : ℕ} (hu : u < fib (t + 1))
    (e : value t u v = value t a b) : u ≤ a := by
  by_contra! h
  have d : fib (t + 1) ∣ (u - a) * fib t := by
    refine ⟨b - v, ?_⟩
    unfold value at e
    rw [Nat.sub_mul, Nat.mul_sub, mul_comm (fib (t + 1)) b, mul_comm (fib (t + 1)) v]
    omega
  have dd : fib (t + 1) ∣ u - a :=
    (fib_coprime_fib_succ t).symm.dvd_of_dvd_mul_right d
  have := Nat.le_of_dvd (by omega) dd
  omega

private theorem earlier {s t a b : ℕ} (h : t < s) :
    ∃ c d, c ≤ d ∧ value s a b = value t c d := by
  induction s, h using Nat.le_induction generalizing a b with
  | base => exact ⟨b, a + b, by omega, shift _ _ _⟩
  | succ s _ ih => rw [shift]; exact ih

private theorem low (t u v : ℕ) : (u + v) * fib t ≤ value t u v := by
  rw [add_mul, value]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left v fib_le_fib_succ) _

private theorem high (t u v : ℕ) : value t u v ≤ (u + v) * fib (t + 1) := by
  rw [add_mul, value]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left u fib_le_fib_succ) _

private theorem left_order {t u v a b : ℕ} (ht : 2 ≤ t) (hu : u < fib (t + 1))
    (e : value t u v = value t a b) : u + v ≤ a + b ∧ b ≤ v := by
  have h := minimal_left hu e
  have pos : 0 < fib (t + 1) := fib_pos.mpr (by omega)
  unfold value at e
  constructor
  · by_contra! lt
    have cmp := Nat.mul_lt_mul_of_pos_right lt pos
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.mul_le_mul_left d (fib_le_fib_succ (n := t))]
  · by_contra! lt
    have := Nat.mul_lt_mul_of_pos_right lt pos
    have := Nat.mul_le_mul_right (fib t) h
    omega

private theorem optimal {t u v : ℕ} (ht : 2 ≤ t) (hu : u < fib (t + 1)) (hv : v < u) :
    Optimal (value t u v) (u + v) := by
  refine ⟨possible _ _ _, ?_⟩
  intro c h
  obtain ⟨s, a, b, _, eq, le⟩ := reduced h
  apply le_trans _ le
  rcases lt_trichotomy s t with hs | hs | hs
  · have bound := calc
      (u + v) * fib t ≤ value t u v := low _ _ _
      _ = value s a b := eq.symm
      _ ≤ (a + b) * fib (s + 1) := high _ _ _
      _ ≤ (a + b) * fib t := Nat.mul_le_mul_left _ (fib_mono hs)
    exact Nat.le_of_mul_le_mul_right bound (fib_pos.mpr (by omega))
  · subst s
    exact (left_order ht hu eq.symm).1
  · obtain ⟨p, q, pq, he⟩ := earlier (a := a) (b := b) hs
    rw [he] at eq
    have := minimal_left hu eq.symm
    have := (left_order ht hu eq.symm).2
    omega

private theorem normal {x m : ℕ} (hm : 0 < m) (h : Optimal x m) :
    ∃ t u v, 2 ≤ t ∧ u + v = m ∧ value t u v = x ∧ v < u ∧ u < fib (t + 1) := by
  obtain ⟨s, p, q, hs, he, hle⟩ := reduced h.1
  have pos : ∃ t u v, 2 ≤ t ∧ u + v = m ∧ value t u v = x ∧ 0 < u := by
    have hp : p + q = m := le_antisymm hle (h.2 _ (he ▸ possible s p q))
    by_cases h0 : p = 0
    · subst p
      refine ⟨s + 1, q, 0, by omega, by omega, ?_, by omega⟩
      simpa [value] using he
    exact ⟨s, p, q, hs, hp, he, by omega⟩
  obtain ⟨t, u, v, ht, rfl, rfl, hu⟩ := pos
  refine ⟨t, u, v, ht, rfl, rfl, ?_, ?_⟩
  · by_contra! hv
    have eq : value (t + 1) (v - u) u = value t u v := by
      rw [shift, Nat.sub_add_cancel hv]
    have := h.2 _ (eq ▸ possible (t + 1) (v - u) u)
    omega
  · by_contra! hs
    have eq : value t (u - fib (t + 1)) (v + fib t) = value t u v := by
      unfold value
      rw [Nat.sub_mul, add_mul, mul_comm (fib t) (fib (t + 1))]
      have := Nat.mul_le_mul_right (fib t) hs
      omega
    have := h.2 _ (eq ▸ possible t _ _)
    have := fib_lt_fib_succ ht
    omega

private theorem scale_exists (m : ℕ) :
    ∃ t, 2 ≤ t ∧ m + 3 ≤ 2 * fib (t + 1) := by
  refine ⟨m + 4, by omega, ?_⟩
  have := Nat.le_fib_self (n := m + 4 + 1) (by omega)
  omega

/-- Smallest scale with room for a normal pair of seed sum m. -/
def scale (m : ℕ) := Nat.find (scale_exists m)

def left (m : ℕ) := min m (fib (scale m + 1) - 1)

/-- The explicit first occurrence. -/
def firstValue (m : ℕ) :=
  left m * fib (scale m) + (m - left m) * fib (scale m + 1)

private theorem candidate {m : ℕ} (hm : 0 < m) : Optimal (firstValue m) m := by
  have hs := Nat.find_spec (scale_exists m)
  change 2 ≤ scale m ∧ m + 3 ≤ 2 * fib (scale m + 1) at hs
  have h := optimal (t := scale m) (u := left m) (v := m - left m)
    hs.1 (by unfold left; omega) (by unfold left; omega)
  rwa [Nat.add_sub_of_le (show left m ≤ m by unfold left; omega)] at h

private theorem split_value (t u v : ℕ) :
    value t u v = (u + v) * fib t + v * (fib (t + 1) - fib t) := by
  unfold value
  rw [add_mul, Nat.mul_sub]
  have := Nat.mul_le_mul_left v (fib_le_fib_succ (n := t))
  omega

/-- A representation whose optimal seed sum is at least m cannot
precede our candidate. The gap is at least the difference of costs. -/
private theorem compare {m p x : ℕ} (hm : 0 < m) (le : m ≤ p) (h : Optimal x p) :
    firstValue m + (p - m) ≤ x := by
  obtain ⟨s, a, b, hs, hab, rfl, ha, hb⟩ := normal (by omega) h
  have st : scale m ≤ s := Nat.find_min' (scale_exists m) ⟨hs, by omega⟩
  have sm : left m + (m - left m) = m := by unfold left; omega
  have cmp (d : ℕ) (hd : 0 < d) : m * d + (p - m) ≤ p * d := by
    have := Nat.le_mul_of_pos_right (p - m) hd
    rw [Nat.sub_mul] at this
    have := Nat.mul_le_mul_right d le
    omega
  change value (scale m) (left m) (m - left m) + (p - m) ≤ _
  rcases st.eq_or_lt with eq | lt
  · subst s
    have bl : m - left m ≤ b := by unfold left; omega
    rw [split_value, split_value, sm, hab]
    have := cmp (fib (scale m)) (fib_pos.mpr (by omega))
    have := Nat.mul_le_mul_right (fib (scale m + 1) - fib (scale m)) bl
    omega
  calc
    _ ≤ m * fib (scale m + 1) + (p - m) := by
      have h' := high (scale m) (left m) (m - left m)
      rw [sm] at h'
      exact Nat.add_le_add_right h' _
    _ ≤ p * fib (scale m + 1) := cmp _ (fib_pos.mpr (by omega))
    _ ≤ p * fib s := Nat.mul_le_mul_left p (fib_mono lt)
    _ ≤ value s a b := by rw [← hab]; exact low _ _ _

theorem formula (m : ℕ) (hm : 0 < m) : First m (firstValue m) := by
  refine ⟨candidate hm, fun y hy => ?_⟩
  simpa using compare hm le_rfl hy

theorem strictly_increasing {m p : ℕ} (hm : 0 < m) (h : m < p) :
    firstValue m < firstValue p := by
  have := compare hm h.le (candidate (show 0 < p by omega))
  omega

end LeastSeed
