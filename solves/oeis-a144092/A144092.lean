import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The parity support of shifted Rueppel determinants

The README passes from Barry's backward shifts (A144092 and A144093)
to the forward shifts below. We prove that step by unit triangular elimination. We work over the
two-element field, where permutations carry no signs.
-/

open Matrix Finset

namespace HankelParity

abbrev F := ZMod 2

/-- Indicator of one less than a power of two, indexed from zero. -/
def r (m : ℕ) : F :=
  if m = 0 then 1 else if m % 2 = 1 then r (m / 2) else 0
termination_by m
decreasing_by omega

private theorem r_odd (m : ℕ) : r (2 * m + 1) = r m := by
  rw [r, if_neg (by omega), if_pos (by omega), show (2 * m + 1) / 2 = m by omega]

private theorem r_even (m : ℕ) (h : 0 < m) : r (2 * m) = 0 := by
  rw [r, if_neg (by omega), if_neg (by omega)]

def hankel (d e : ℕ) : Matrix (Fin d) (Fin d) F :=
  of fun i j => r (e + i.val + j.val)

def D (d e : ℕ) := (hankel d e).det

/-- For an even shift 2b, remove the possible initial entry at zero. -/
private def cross (d b : ℕ) : Matrix (Fin d) (Fin d) F :=
  of fun i j => if (i.val + j.val) % 2 = 1 then r (2 * b + i.val + j.val) else 0

private theorem cross_pos (d b : ℕ) (hb : 0 < b) : hankel d (2 * b) = cross d b := by
  ext i j
  simp only [hankel, cross, of_apply]
  split
  · rfl
  · rename_i h
    rw [show 2 * b + i.val + j.val = 2 * (b + (i.val + j.val) / 2) by omega,
      r_even _ (by omega)]

private def splitParity (d u v : ℕ) (hu : u = (d + 1) / 2) (hv : v = d / 2) :
    Fin u ⊕ Fin v ≃ Fin d where
  toFun
    | .inl i => ⟨2 * i.val, by omega⟩
    | .inr i => ⟨2 * i.val + 1, by omega⟩
  invFun i := if _h : i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
    else .inr ⟨i.val / 2, by omega⟩
  left_inv := by
    rintro (i | i) <;> simp only <;> split <;> first | omega | (congr 1; apply Fin.ext; simp only; omega)
  right_inv := by
    intro i
    dsimp only
    by_cases h : i.val % 2 = 0
    · rw [dif_pos h]
      apply Fin.ext
      simp only
      omega
    · rw [dif_neg h]
      apply Fin.ext
      simp only
      omega

private theorem odd_shift (d u v b : ℕ) (hu : u = (d + 1) / 2) (hv : v = d / 2) :
    D d (2 * b + 1) = D u b * D v (b + 1) := by
  let p := splitParity d u v hu hv
  have blocks : (hankel d (2 * b + 1)).submatrix p p =
      fromBlocks (hankel u b) 0 0 (hankel v (b + 1)) := by
    ext (i | i) (j | j) <;> simp [p, splitParity, hankel]
    · rw [show 2 * b + 1 + 2 * i.val + 2 * j.val = 2 * (b + i.val + j.val) + 1 by omega, r_odd]
    · rw [show 2 * b + 1 + 2 * i.val + (2 * j.val + 1) =
        2 * (b + i.val + j.val + 1) by omega, r_even _ (by omega)]
    · rw [show 2 * b + 1 + (2 * i.val + 1) + 2 * j.val =
        2 * (b + i.val + j.val + 1) by omega, r_even _ (by omega)]
    · rw [show 2 * b + 1 + (2 * i.val + 1) + (2 * j.val + 1) =
        2 * (b + 1 + i.val + j.val) + 1 by omega, r_odd]
  unfold D
  rw [← det_submatrix_equiv_self p, blocks, det_fromBlocks_zero₁₂]

private theorem even_size (a b : ℕ) : (cross (2 * a) b).det = D a b * D a b := by
  let p := splitParity (2 * a) a a (by omega) (by omega)
  let swap := Equiv.sumComm (Fin a) (Fin a)
  have blocks : ((cross (2 * a) b).submatrix p p).submatrix id swap =
      fromBlocks (hankel a b) 0 0 (hankel a b) := by
    ext (i | i) (j | j) <;> simp [p, splitParity, swap, cross, hankel]
    all_goals
      first
      | rw [show 2 * b + 2 * i.val + (2 * j.val + 1) =
          2 * (b + i.val + j.val) + 1 by omega, r_odd]
      | rw [show 2 * b + (2 * i.val + 1) + 2 * j.val =
          2 * (b + i.val + j.val) + 1 by omega, r_odd]
      | intro h; omega
  have h := congrArg det blocks
  rw [det_permute', det_submatrix_equiv_self, det_fromBlocks_zero₁₂] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign swap) with s | s <;>
    simp [s, show (-1 : F) = 1 by decide] at h <;> exact h

private theorem odd_size (a b : ℕ) : (cross (2 * a + 1) b).det = 0 := by
  rw [det_apply]
  apply sum_eq_zero
  intro σ _
  have hit : ∃ i : Fin (2 * a + 1), ((σ i).val + i.val) % 2 ≠ 1 := by
    by_contra! h
    let e (i : Fin (a + 1)) : Fin (2 * a + 1) := ⟨2 * i.val, by omega⟩
    have par (i : Fin (a + 1)) : (σ (e i)).val % 2 = 1 := by
      have hi := h (e i)
      change ((σ (e i)).val + 2 * i.val) % 2 = 1 at hi
      omega
    let f (i : Fin (a + 1)) : Fin a := ⟨(σ (e i)).val / 2, by have := par i; omega⟩
    have inj : Function.Injective f := by
      intro i j hij
      have hi := par i
      have hj := par j
      have hval := congrArg Fin.val hij
      change (σ (e i)).val / 2 = (σ (e j)).val / 2 at hval
      have he := σ.injective (show σ (e i) = σ (e j) from Fin.ext (by omega))
      have he' : 2 * i.val = 2 * j.val := congrArg Fin.val he
      exact Fin.ext (by omega)
    simpa using Fintype.card_le_of_injective f inj
  obtain ⟨i, hi⟩ := hit
  rw [prod_eq_zero (mem_univ i) (by simp [cross, hi]), smul_zero]

private theorem cross_entry {d : ℕ} (i j : Fin d) (pos : 0 < i.val + j.val) :
    hankel d 0 i j = cross d 0 i j := by
  simp only [hankel, cross, of_apply, mul_zero, zero_add]
  split
  · rfl
  · rename_i h
    rw [show i.val + j.val = 2 * ((i.val + j.val) / 2) by omega, r_even _ (by omega)]

/-- Cofactor expansion isolates the one exceptional even index. -/
private theorem at_zero (d : ℕ) : D (d + 1) 0 = (cross (d + 1) 0).det + D d 2 := by
  have minor (j : Fin (d + 1)) :
      (hankel (d + 1) 0).submatrix Fin.succ j.succAbove =
      (cross (d + 1) 0).submatrix Fin.succ j.succAbove := by
    ext i k
    apply cross_entry
    simp
  have corner : (hankel (d + 1) 0).submatrix Fin.succ (0 : Fin (d + 1)).succAbove =
      hankel d 2 := by
    ext i j
    simp [hankel]
    congr 1
    omega
  unfold D
  rw [det_succ_row_zero, det_succ_row_zero (cross (d + 1) 0), ← sub_eq_iff_eq_add',
    ← sum_sub_distrib, sum_eq_single (0 : Fin (d + 1))]
  · rw [corner]
    simp [cross, hankel, show r 0 = 1 by rw [r]; simp]
  · intro i _ hi
    rw [minor, cross_entry 0 i (by simpa using Fin.pos_of_ne_zero hi), sub_self]
  · simp

private theorem det_empty (e : ℕ) : D 0 e = 1 := by simp [D]

private theorem unshifted (d : ℕ) : D d 0 = 1 ∧ D d 1 = 1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · simp [hd, det_empty]
    constructor
    · rcases Nat.even_or_odd d with ⟨a, ha⟩ | ⟨a, ha⟩
      · have hp : 0 < a := by omega
        obtain _ | a := a
        · omega
        rw [show d = 2 * a + 1 + 1 by omega, at_zero,
          show 2 * a + 1 + 1 = 2 * (a + 1) by omega, even_size, (ih (a + 1) (by omega)).1]
        have hz : D (2 * a + 1) 2 = 0 := by
          unfold D
          rw [cross_pos _ 1 (by decide), odd_size]
        rw [hz, add_zero, mul_one]
      · rw [ha, at_zero, odd_size, zero_add]
        unfold D
        rw [cross_pos _ 1 (by decide), even_size, (ih a (by omega)).2, mul_one]
    · rw [odd_shift d ((d + 1) / 2) (d / 2) 0 rfl rfl]
      have he : D ((d + 1) / 2) 0 = 1 := by
        by_cases h : d = 1
        · rw [h]
          change D (0 + 1) 0 = 1
          rw [at_zero, odd_size 0, det_empty, zero_add]
        exact (ih _ (by omega)).1
      rw [he, (ih (d / 2) (by omega)).2, mul_one]

/-- Every binary scale up to e tests one of the two endpoints. -/
def Aligned (d e : ℕ) : Prop :=
  ∀ j : ℕ, 2 ^ j ≤ e → 2 ^ (j + 1) ∣ d ∨ 2 ^ (j + 1) ∣ d + e

private theorem halve (a b : ℕ) : Aligned (2 * a) (2 * b) ↔ Aligned a b := by
  constructor
  · intro h j hj
    have t := h (j + 1) (by rw [pow_succ]; omega)
    rw [pow_succ' 2 (j + 1), ← Nat.left_distrib, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at t
    exact t
  · rintro h (_ | j) hj
    · exact .inl (by simp)
    · rw [pow_succ] at hj
      rw [pow_succ' 2 (j + 1), ← Nat.left_distrib,
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 2), Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      exact h j (by omega)

private theorem incompatible {j x : ℕ} (h : 2 ^ (j + 1) ∣ x) (h' : 2 ^ (j + 1) ∣ x + 1) :
    False := by
  have h₂ : 2 ∣ 2 ^ (j + 1) := by rw [pow_succ']; exact dvd_mul_right _ _
  have := h₂.trans h
  have := h₂.trans h'
  omega

private theorem boundary {a j : ℕ} (h : 2 ^ j ∣ a) :
    2 ^ (j + 1) ∣ a ∨ 2 ^ (j + 1) ∣ a + 2 ^ j := by
  obtain ⟨t, rfl⟩ := h
  rw [pow_succ, ← Nat.mul_succ]
  rcases Nat.even_or_odd t with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact .inl ⟨i, by rw [hi]; ring⟩
  · exact .inr ⟨i + 1, by rw [hi, Nat.succ_eq_add_one]; ring⟩

/-- At a power of two the last test only needs divisibility at the previous scale. -/
private theorem next_test {a b : ℕ}
    (h : ∀ j : ℕ, 2 ^ j ≤ b → 2 ^ (j + 1) ∣ a ∨ 2 ^ (j + 1) ∣ a + (b + 1)) :
    Aligned a (b + 1) := by
  intro j hj
  rcases Nat.eq_or_lt_of_le hj with he | lt
  · rw [← he]
    apply boundary
    cases j with
    | zero => simp
    | succ j =>
      have t := h j (by rw [pow_succ] at he; omega)
      rw [← he, ← Nat.dvd_add_iff_left (dvd_refl (2 ^ (j + 1)))] at t
      exact t.elim id id
  exact h j (by omega)

private theorem odd_right (a b : ℕ) :
    Aligned (2 * a) (2 * b + 1) ↔ Aligned a b ∧ Aligned a (b + 1) := by
  constructor
  · intro h
    have cut (j : ℕ) (hj : 2 ^ j ≤ b) : 2 ^ (j + 1) ∣ a := by
      rcases h (j + 1) (by rw [pow_succ]; omega) with yes | no
      · rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at yes
        exact yes
      · rw [pow_succ'] at no
        have := (dvd_mul_right 2 _).trans no
        omega
    exact ⟨fun j hj => .inl (cut j hj), next_test fun j hj => .inl (cut j hj)⟩
  · rintro ⟨h, h'⟩ (_ | j) hj
    · exact .inl (by simp)
    rw [pow_succ] at hj
    left
    rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    rcases h j (by omega) with y | t
    · exact y
    rcases h' j (by omega) with y | t'
    · exact y
    rw [← Nat.add_assoc] at t'
    exact (incompatible t t').elim

private theorem odd_both (a b : ℕ) :
    Aligned (2 * a + 1) (2 * b + 1) ↔ Aligned (a + 1) b ∧ Aligned a (b + 1) := by
  constructor
  · intro h
    have cut (j : ℕ) (hj : 2 ^ j ≤ b) : 2 ^ (j + 1) ∣ a + (b + 1) := by
      rcases h (j + 1) (by rw [pow_succ]; omega) with no | yes
      · rw [pow_succ'] at no
        have := (dvd_mul_right 2 _).trans no
        omega
      · rw [pow_succ', show 2 * a + 1 + (2 * b + 1) = 2 * (a + (b + 1)) by omega,
          Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at yes
        exact yes
    exact ⟨fun j hj => .inr (by rw [show a + 1 + b = a + (b + 1) by omega]; exact cut j hj),
      next_test fun j hj => .inr (cut j hj)⟩
  · rintro ⟨h, h'⟩ (_ | j) hj
    · right
      simp only [zero_add, pow_one]
      omega
    rw [pow_succ] at hj
    right
    rw [pow_succ', show 2 * a + 1 + (2 * b + 1) = 2 * (a + (b + 1)) by omega,
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    rcases h' j (by omega) with t | y
    · rcases h j (by omega) with t' | y
      · exact (incompatible t t').elim
      rw [show a + 1 + b = a + (b + 1) by omega] at y
      exact y
    exact y

/-- Complete support criterion for all forward shifts and all sizes. -/
theorem support (d e : ℕ) : D d e ≠ 0 ↔ Aligned d e := by
  by_cases hd : d = 0
  · simp [hd, det_empty, Aligned]
  by_cases he : e = 0
  · subst e
    rw [(unshifted d).1]
    exact iff_of_true one_ne_zero (fun j hj => by
      have : 0 < 2 ^ j := by positivity
      omega)
  rcases Nat.even_or_odd e with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [show e = 2 * b by omega]
    have h : 0 < b := by omega
    rcases Nat.even_or_odd d with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [show d = 2 * a by omega, halve, D, cross_pos _ _ h, even_size, mul_ne_zero_iff,
        and_self, support a b]
    · rw [ha, D, cross_pos _ _ h, odd_size]
      refine iff_of_false (by simp) ?_
      intro ht
      have := ht 0 (by simp; omega)
      simp only [zero_add, pow_one] at this
      omega
  · rw [hb]
    rcases Nat.even_or_odd d with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [show d = 2 * a by omega, odd_right, odd_shift _ a a b (by omega) (by omega),
        mul_ne_zero_iff, support a b, support a (b + 1)]
    · rw [ha, odd_both, odd_shift _ (a + 1) a b (by omega) (by omega),
        mul_ne_zero_iff, support (a + 1) b, support a (b + 1)]
termination_by d + e
decreasing_by all_goals omega

private theorem power_row {s d : ℕ} (hd : d < 2 ^ s) : Aligned d (2 ^ s - d) := by
  intro j hj
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · exact .inl (dvd_zero _)
  right
  rw [Nat.add_sub_of_le hd.le]
  exact pow_dvd_pow _ (by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ j by omega)
    omega)

private theorem translate {t s d : ℕ} (ht : t < 2 ^ s) :
    Aligned (2 ^ s + d) t ↔ Aligned d t := by
  have div (j : ℕ) (hj : 2 ^ j ≤ t) : 2 ^ (j + 1) ∣ 2 ^ s := by
    apply pow_dvd_pow
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ j by omega)
    omega
  constructor <;> intro h j hj <;> specialize h j hj
  · rwa [← Nat.dvd_add_iff_right (div j hj), Nat.add_assoc, ← Nat.dvd_add_iff_right (div j hj)] at h
  · rwa [← Nat.dvd_add_iff_right (div j hj), Nat.add_assoc, ← Nat.dvd_add_iff_right (div j hj)]

private theorem gap {s t d : ℕ} (ht : 0 < t) (ht' : t < 2 ^ s) (hd : 0 < d)
    (hd' : d < 2 ^ s) : ¬ Aligned d (2 ^ s + t - d) := by
  intro h
  let u := max (2 ^ s - d) t
  have hu : 0 < u := by unfold u; omega
  have hu' : u < 2 ^ s := by unfold u; omega
  let j := Nat.log 2 u
  have bound : 2 ^ j ≤ u := Nat.pow_log_le_self 2 hu.ne'
  have bound' : u < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  have div : 2 ^ (j + 1) ∣ 2 ^ s := by
    apply pow_dvd_pow
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ j by omega)
    omega
  have h₁ : 2 ^ s - d ≤ u := le_max_left _ _
  have h₂ : t ≤ u := le_max_right _ _
  rcases h j (by unfold u at bound; omega) with ha | ha
  · have := Nat.le_of_dvd (by omega : 0 < 2 ^ s - d) (Nat.dvd_sub div ha)
    omega
  · rw [Nat.add_sub_of_le (by omega), ← Nat.dvd_add_iff_right div] at ha
    have := Nat.le_of_dvd ht ha
    omega

/-- The d-index runs in reverse order through row N - 1 of Barry's triangle. -/
def weight (N d : ℕ) : ℕ := if D d (N - d) ≠ 0 then 1 else 0

def row (N : ℕ) : ℕ := ∑ d ∈ range N, weight N d

theorem row_power (s : ℕ) : row (2 ^ s) = 2 ^ s := by
  have h (d : ℕ) (hd : d ∈ range (2 ^ s)) : weight (2 ^ s) d = 1 :=
    if_pos ((support _ _).mpr (power_row (mem_range.mp hd)))
  unfold row
  rw [sum_congr rfl h]
  simp

theorem row_add (s t : ℕ) (ht : 0 < t) (ht' : t < 2 ^ s) :
    row (2 ^ s + t) = row t + 1 := by
  have head : ∑ d ∈ range (2 ^ s), weight (2 ^ s + t) d = 1 := by
    rw [sum_eq_single 0]
    · simp [weight, det_empty]
    · intro d hd hn
      exact if_neg (fun h => gap ht ht' (Nat.pos_of_ne_zero hn) (mem_range.mp hd)
        ((support _ _).mp h))
    · simp
  unfold row
  rw [sum_range_add, head, add_comm]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  simp only [weight, Nat.add_sub_add_left]
  have eq := (support (2 ^ s + d) (t - d)).trans
    ((translate (by omega : t - d < 2 ^ s)).trans (support d (t - d)).symm)
  simp only [eq]

/-! ## Returning to the untransformed matrix -/

theorem middle (m : ℕ) : ((m.choose (m / 2) : ℕ) : F) = r m := by
  by_cases h : m = 0
  · subst m
    rw [r]
    simp
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [show m / 2 = t by omega, show m = 2 * t by omega, r_even _ (by omega),
      ZMod.natCast_eq_zero_iff]
    exact Nat.two_dvd_centralBinom_of_one_le (by omega : 0 < t)
  · have lucas := (ZMod.natCast_eq_natCast_iff (m.choose t) _ 2).mpr
        (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := t))
    have low : (m % 2).choose (t % 2) = 1 := by
      rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with e | e <;>
        rw [show m % 2 = 1 by omega, e] <;> decide
    rw [low, one_mul, show m / 2 = t by omega] at lucas
    rw [show m / 2 = t by omega, lucas, middle t, ht, r_odd]
termination_by m
decreasing_by omega

private theorem square (x : F) : x * x = x := by revert x; decide

private theorem reflect (n l : ℕ) (hl : l ≤ n + 1) :
    (∑ i ∈ range l, r (n + 1 - l + i) * r (n - (n + 1 - l + i))) =
    ∑ i ∈ range l, r i * r (n - i) := by
  rw [← sum_range_reflect (fun i => r i * r (n - i))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [mul_comm, show n - (n + 1 - l + i) = l - 1 - i by omega,
    show n - (l - 1 - i) = n + 1 - l + i by omega]

/-- Pair complementary terms. Only a middle term can survive in characteristic two. -/
private theorem convolution (n : ℕ) :
    ∑ i ∈ range (n + 1), r i * r (n - i) = r (n + 1) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h := reflect n m (by omega)
    rw [show n + 1 - m = m + 1 by omega] at h
    rw [show n + 1 = m + 1 + m by omega, sum_range_add, h, sum_range_succ, add_right_comm,
      CharTwo.add_self_eq_zero, zero_add, show n - m = m by omega, square,
      show m + 1 + m = 2 * m + 1 by omega, r_odd]
  · have h := reflect n (m + 1) (by omega)
    rw [show n + 1 - (m + 1) = m + 1 by omega] at h
    rw [show n + 1 = m + 1 + (m + 1) by omega, sum_range_add, h,
      CharTwo.add_self_eq_zero, ← two_mul, r_even _ (by omega)]

private def upper (N : ℕ) : Matrix (Fin N) (Fin N) F :=
  of fun i j => if i.val < j.val then r (j.val - 1 - i.val) else if i = j then 1 else 0

private def lower (d : ℕ) : Matrix (Fin d) (Fin d) F :=
  of fun i j => if j.val ≤ i.val then r (i.val - j.val) else 0

private theorem det_upper (N : ℕ) : (upper N).det = 1 := by
  have h : (upper N).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    simp [upper, not_lt.mpr hj.le, hj.ne']
  rw [det_of_isUpperTriangular h]
  simp [upper]

private theorem det_lower (d : ℕ) : (lower d).det = 1 := by
  have h : (lower d).IsLowerTriangular := by
    intro i j hj
    change i < j at hj
    simp [lower, not_le.mpr hj]
  rw [det_of_isLowerTriangular _ h]
  simp [lower, show r 0 = 1 by rw [r]; simp]

private def entry (k i j : ℕ) : F := if k ≤ i + j then r (i + j - k) else 0

/-- Barry's signed Hankel transform reduced modulo two. The sign becomes one. -/
def barry (N k : ℕ) : Matrix (Fin N) (Fin N) F :=
  of fun i j => if k ≤ i.val + j.val then
    (((i.val + j.val - k).choose ((i.val + j.val - k) / 2) : ℕ) : F) else 0

private theorem upper_apply {N : ℕ} (k : ℕ) (i j : Fin N) :
    (barry N k * upper N) i j = entry k i.val j.val +
      ∑ t ∈ range j.val, entry k i.val t * r (j.val - 1 - t) := by
  rw [mul_apply]
  simp only [barry, upper, of_apply, middle, ← Fin.val_inj]
  change (∑ t : Fin N, entry k i.val t.val *
    (if t.val < j.val then r (j.val - 1 - t.val) else if t.val = j.val then 1 else 0)) = _
  let f (t : ℕ) := entry k i.val t *
    (if t < j.val then r (j.val - 1 - t) else if t = j.val then 1 else 0)
  rw [Fin.sum_univ_eq_sum_range f]
  have trunc : ∑ t ∈ range N, f t = ∑ t ∈ range (j.val + 1), f t := by
    symm
    refine sum_subset (range_mono j.isLt) fun t _ ht => ?_
    simp only [mem_range] at ht
    simp [f, show ¬ t < j.val by omega, show t ≠ j.val by omega]
  rw [trunc, sum_range_succ, add_comm]
  congr 1
  · simp [f]
  · apply sum_congr rfl
    intro t ht
    simp [f, mem_range.mp ht]

private theorem top {N k : ℕ} (i j : Fin N) (hi : i.val ≤ k) :
    (barry N k * upper N) i j = if k - i.val = j.val then 1 else 0 := by
  rw [upper_apply]
  rcases lt_trichotomy j.val (k - i.val) with lt | eq | gt
  · have h (t : ℕ) (ht : t ∈ range j.val) : entry k i.val t * r (j.val - 1 - t) = 0 := by
      have := mem_range.mp ht
      simp [entry, show ¬ k ≤ i.val + t by omega]
    rw [sum_eq_zero h, if_neg lt.ne']
    simp [entry, show ¬ k ≤ i.val + j.val by omega]
  · have h (t : ℕ) (ht : t ∈ range j.val) : entry k i.val t * r (j.val - 1 - t) = 0 := by
      have := mem_range.mp ht
      simp [entry, show ¬ k ≤ i.val + t by omega]
    rw [sum_eq_zero h, if_pos eq.symm]
    simp [entry, show i.val + j.val = k by omega, show r 0 = 1 by rw [r]; simp]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k - i.val + 1 ≤ j.val by omega)
    have h (t : ℕ) (ht : t ∈ range (k - i.val)) : entry k i.val t * r (j.val - 1 - t) = 0 := by
      have := mem_range.mp ht
      simp [entry, show ¬ k ≤ i.val + t by omega]
    rw [if_neg gt.ne, show j.val = k - i.val + (m + 1) by omega, sum_range_add]
    have van (t : ℕ) (ht : t ∈ range (k - i.val)) :
        entry k i.val t * r (k - i.val + (m + 1) - 1 - t) = 0 := by
      simpa only [show j.val = k - i.val + (m + 1) by omega] using h t ht
    rw [sum_eq_zero van, zero_add]
    have term (t : ℕ) : entry k i.val (k - i.val + t) = r t := by
      simp [entry, show i.val + (k - i.val + t) = k + t by omega]
    simp only [term, show ∀ t, k - i.val + (m + 1) - 1 - (k - i.val + t) = m - t
      from fun t => by omega]
    rw [convolution, CharTwo.add_self_eq_zero]

private theorem bottom {N k a : ℕ} (i j : Fin N) (hi : i.val = k + 1 + a) :
    (barry N k * upper N) i j =
      ∑ t ∈ range (a + 1), r t * r (a + j.val - t) := by
  have he (t : ℕ) : entry k i.val t = r (a + 1 + t) := by
    simp [entry, show i.val + t = k + (a + 1 + t) by omega]
  rw [upper_apply]
  simp only [he]
  have h := convolution (a + j.val)
  rw [show a + j.val + 1 = a + 1 + j.val by omega, sum_range_add] at h
  simp only [show ∀ t, a + j.val - (a + 1 + t) = j.val - 1 - t from fun t => by omega] at h
  rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem lower_apply {d : ℕ} (e : ℕ) (i j : Fin d) :
    (lower d * hankel d e) i j =
      ∑ t ∈ range (i.val + 1), r t * r (i.val + (e + j.val) - t) := by
  let f (t : ℕ) := (if t ≤ i.val then r (i.val - t) else 0) * r (e + t + j.val)
  rw [mul_apply]
  change ∑ t : Fin d, f t.val = _
  rw [Fin.sum_univ_eq_sum_range f]
  have trunc : ∑ t ∈ range d, f t = ∑ t ∈ range (i.val + 1), f t := by
    symm
    refine sum_subset (range_mono i.isLt) fun t _ ht => ?_
    simp only [mem_range] at ht
    simp [f, show ¬ t ≤ i.val by omega]
  rw [trunc, ← sum_range_reflect f]
  apply sum_congr rfl
  intro t ht
  have := mem_range.mp ht
  simp [f, show i.val - (i.val - t) = t by omega,
    show e + (i.val - t) + j.val = i.val + (e + j.val) - t by omega]

/-- Unit triangular elimination leaves a row reversal and a smaller forward Hankel block. -/
theorem backward (N k d : ℕ) (h : k + 1 + d = N) : (barry N k).det = D d (k + 1) := by
  subst N
  let p : Fin (k + 1) ⊕ Fin d ≃ Fin (k + 1 + d) := finSumFinEquiv
  let M := barry (k + 1 + d) k * upper (k + 1 + d)
  let J := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F).submatrix Fin.revPerm id
  let K : Matrix (Fin d) (Fin (k + 1)) F :=
    of fun i j => M (p (.inr i)) (p (.inl j))
  have block : M.submatrix p p = fromBlocks J 0 K (lower d * hankel d (k + 1)) := by
    ext (i | i) (j | j)
    · rw [submatrix_apply, fromBlocks_apply₁₁]
      unfold M
      rw [top (hi := by simp [p]; omega)]
      by_cases h : k - i.val = j.val <;> simp [p, J, one_apply, ← Fin.val_inj, h]
    · rw [submatrix_apply, fromBlocks_apply₁₂]
      unfold M
      rw [top (hi := by simp [p]; omega)]
      simp [p, show k - i.val ≠ k + 1 + j.val by omega]
    · rfl
    · rw [submatrix_apply, fromBlocks_apply₂₂]
      unfold M
      rw [bottom (a := i.val) (hi := by simp [p]), lower_apply]
      simp [p]
  have detJ : J.det = 1 := by
    unfold J
    rw [det_permute, det_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := k + 1))) with s | s <;>
      simp [s, show (-1 : F) = 1 by decide]
  have h := congrArg det block
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₁₂, detJ, one_mul, det_mul (lower d), det_lower,
    one_mul] at h
  unfold M at h
  rw [det_mul, det_upper, mul_one] at h
  exact h

/-- A061338 by its binary recurrence, including its value at 0. -/
def mergeCost (N : ℕ) : ℕ :=
  if _ : N = 0 then 0 else
    let p := 2 ^ Nat.log 2 N
    if p = N then N else mergeCost (N - p) + 1
termination_by N
decreasing_by
  have : 0 < 2 ^ Nat.log 2 N := by positivity
  omega

theorem matches_cost (N : ℕ) : row N = mergeCost N := by
  rw [mergeCost]
  split
  · rename_i h
    simp [row, h]
  · rename_i h
    have low := Nat.pow_log_le_self 2 h
    have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    rw [pow_succ] at high
    dsimp only
    split
    · rename_i eq
      exact eq ▸ row_power (Nat.log 2 N)
    · rename_i ne
      let s := Nat.log 2 N
      let t := N - 2 ^ s
      have ht : 0 < t := by unfold t s; omega
      have ht' : t < 2 ^ s := by unfold t s; omega
      have hrow := row_add s t ht ht'
      rw [show 2 ^ s + t = N by unfold t s; omega, matches_cost t] at hrow
      exact hrow
termination_by N
decreasing_by
  have : 0 < 2 ^ Nat.log 2 N := by positivity
  omega

/-- Paul Barry's row-sum conjecture in A144092 and A144093. -/
theorem barry_row (n : ℕ) :
    (∑ k ∈ range (n + 1), if (barry (n + 1) k).det ≠ 0 then 1 else 0) =
      mergeCost (n + 1) := by
  rw [← matches_cost, row, ← sum_range_reflect (weight (n + 1))]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [backward (n + 1) k (n + 1 - 1 - k) (by omega), weight,
    show n + 1 - (n + 1 - 1 - k) = k + 1 by omega]

/-- Signed entry with the zero-based row and column conventions of A144092. -/
def signedEntry (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((k + 1).choose 2) *
    (of (fun i j : Fin (n + 1) =>
      if k ≤ i.val + j.val then
        (((i.val + j.val - k).choose ((i.val + j.val - k) / 2) : ℕ) : ℤ) else 0)).det

theorem reduce_entry (n k : ℕ) : (signedEntry n k : F) = (barry (n + 1) k).det := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := of fun i j =>
    if k ≤ i.val + j.val then
      (((i.val + j.val - k).choose ((i.val + j.val - k) / 2) : ℕ) : ℤ) else 0
  have eq : (Int.castRingHom F).mapMatrix A = barry (n + 1) k := by
    ext i j
    change ((A i j : ℤ) : F) = _
    by_cases h : k ≤ i.val + j.val <;> simp [A, barry, h]
  unfold signedEntry
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, show (-1 : F) = 1 by decide,
    one_pow, one_mul]
  exact ((Int.castRingHom F).map_det A).trans (congrArg det eq)

/-- Count the signed integer determinants that are nonzero modulo two. -/
theorem row_sum (n : ℕ) :
    (∑ k ∈ range (n + 1), if (signedEntry n k : F) ≠ 0 then 1 else 0) =
      mergeCost (n + 1) := by
  simp only [reduce_entry, barry_row]

end HankelParity
