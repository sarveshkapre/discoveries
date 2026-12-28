import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Ternary relabelings and balanced ternary length (A373712)

Digits are most significant first. Ordinary digits range from 0 through 2.
For balanced words the same three symbols represent −1, 0, 1. Use the
empty expansion for zero in both systems.
-/

namespace TernaryOrbits

abbrev Digit := Fin 3
abbrev Word := List Digit

def value : Word → ℕ
  | [] => 0
  | d :: t => d.val * 3 ^ t.length + value t

def balanced : Word → ℤ
  | [] => 0
  | d :: t => ((d.val : ℤ) - 1) * 3 ^ t.length + balanced t

def Canonical : Word → Prop
  | [] => True
  | d :: _ => d ≠ 0

private lemma bound (w : Word) : value w < 3 ^ w.length := by
  induction w with
  | nil => decide
  | cons d t ih =>
    rw [value, List.length_cons, pow_succ]
    have h := Nat.mul_le_mul_right (3 ^ t.length) (show d.val ≤ 2 by omega)
    omega

private lemma leading {w : Word} (hw : Canonical w) {j : ℕ} (hj : j < w.length) :
    3 ^ j ≤ value w := by
  cases w with
  | nil => simp at hj
  | cons d t =>
    change d ≠ 0 at hw
    rw [List.length_cons] at hj
    have h : 1 ≤ d.val := Nat.pos_of_ne_zero fun e => hw (Fin.ext e)
    rw [value]
    have := Nat.mul_le_mul_right (3 ^ t.length) h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show j ≤ t.length by omega)
    omega

private lemma padded {k n : ℕ} (hn : n < 3 ^ k) : ∃ w : Word, w.length = k ∧ value w = n := by
  induction k generalizing n with
  | zero => exact ⟨[], rfl, by simp [value]; omega⟩
  | succ k ih =>
    have hp := Nat.pow_pos (n := k) (by decide : 0 < 3)
    rw [pow_succ'] at hn
    let d : Digit := ⟨n / 3 ^ k, (Nat.div_lt_iff_lt_mul hp).mpr hn⟩
    obtain ⟨w, hw, he⟩ := ih (Nat.mod_lt n hp)
    refine ⟨d :: w, by simp [hw], ?_⟩
    rw [value, he, hw, Nat.mul_comm]
    exact Nat.div_add_mod _ _

/-- Every input admits the canonical representation used below. -/
theorem represent (n : ℕ) : ∃ w : Word, Canonical w ∧ value w = n := by
  have ex : ∃ k : ℕ, n < 3 ^ k :=
    ⟨n, Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)⟩
  obtain ⟨w, hw, he⟩ := padded (Nat.find_spec ex)
  refine ⟨w, ?_, he⟩
  cases w with
  | nil => trivial
  | cons d t =>
    intro h
    subst d
    have ht : n < 3 ^ t.length := by simpa [← he, value] using bound t
    have := Nat.find_min' ex ht
    simp at hw
    omega

private lemma shift (w : Word) :
    2 * balanced w + 3 ^ w.length = 2 * (value w : ℤ) + 1 := by
  induction w with
  | nil => rfl
  | cons d t ih =>
    simp only [balanced, List.length_cons, pow_succ, value, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    linarith

private lemma odd_power (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

private lemma fits (n k : ℕ) :
    (∃ w : Word, w.length = k ∧ balanced w = (n : ℤ)) ↔ 2 * n < 3 ^ k := by
  constructor
  · rintro ⟨w, rfl, he⟩
    have h := shift w
    rw [he] at h
    have hv := bound w
    norm_cast at h
    omega
  · intro h
    have ho := odd_power k
    obtain ⟨w, hw, hv⟩ := padded (n := n + 3 ^ k / 2) (k := k) (by omega)
    have hs := shift w
    rw [hw, hv] at hs
    rw [show (3 : ℤ) ^ k = ↑((3 : ℕ) ^ k) by simp] at hs
    exact ⟨w, hw, by omega⟩

/-- Equality of the ordinary width with the *minimum* balanced width. -/
def SameLength (w : Word) : Prop :=
  IsLeast {k : ℕ | ∃ u : Word, u.length = k ∧ balanced u = (value w : ℤ)} w.length

theorem same_iff {w : Word} (hw : Canonical w) :
    SameLength w ↔ 2 * value w < 3 ^ w.length := by
  refine ⟨fun h => (fits _ _).mp h.1, fun h => ⟨(fits _ _).mpr h, ?_⟩⟩
  intro k hk
  have h' := (fits _ _).mp hk
  by_contra! ht
  have := leading hw ht
  omega

private def complement := Equiv.swap (0 : Digit) 2

private lemma complement_sum (w : Word) :
    value w + value (w.map complement) + 1 = 3 ^ w.length := by
  induction w with
  | nil => rfl
  | cons d t ih =>
    have hd : d.val + (complement d).val = 2 := by fin_cases d <;> decide
    rw [List.map_cons, value, value, List.length_map, List.length_cons, pow_succ]
    have hm := congrArg (· * 3 ^ t.length) hd
    nlinarith

private lemma fixes_one :
    ∀ σ : Equiv.Perm Digit, σ 1 = 1 → σ = Equiv.refl _ ∨ σ = complement := by
  decide +kernel

/-- A fixed point is the least value in its orbit among words retaining full width. -/
def Fixed (w : Word) : Prop :=
  ∀ σ : Equiv.Perm Digit, Canonical (w.map σ) → value w ≤ value (w.map σ)

private lemma below_two (t : Word) : value (1 :: t) < 2 * 3 ^ t.length := by
  have ht := bound t
  change 1 * 3 ^ t.length + value t < _
  omega

private lemma above_two (t : Word) : 2 * 3 ^ t.length ≤ value (2 :: t) :=
  Nat.le_add_right _ _

private lemma digit_cases : ∀ d : Digit, d ≠ 0 → d = 1 ∨ d = 2 := by decide

private lemma fixed_one (t : Word) :
    Fixed (1 :: t) ↔ 2 * value (1 :: t) < 3 ^ (1 :: t).length := by
  have hc := complement_sum (1 :: t)
  constructor
  · intro h
    have := h complement (by change complement 1 ≠ 0; decide)
    omega
  · intro h σ hs
    change σ 1 ≠ 0 at hs
    rcases digit_cases _ hs with h₁ | h₂
    · rcases fixes_one σ h₁ with rfl | rfl
      · simp
      · omega
    · rw [List.map_cons, h₂]
      have h' := above_two (t.map σ)
      rw [List.length_map] at h'
      exact (below_two t).le.trans h'

/-- Sigrist's proposed identification of A373712 and A134025. -/
theorem fixed_iff {w : Word} (hw : Canonical w) : Fixed w ↔ SameLength w := by
  rw [same_iff hw]
  cases w with
  | nil => simp [Fixed, value]
  | cons d t =>
    change d ≠ 0 at hw
    rcases digit_cases _ hw with rfl | rfl
    · exact fixed_one t
    · have h := above_two t
      rw [List.length_cons, pow_succ]
      refine ⟨?_, by omega⟩
      intro hf
      let σ := Equiv.swap (1 : Digit) 2
      have he : σ 2 = 1 := Equiv.swap_apply_right _ _
      have hh := hf σ (by change σ 2 ≠ 0; rw [he]; decide)
      rw [List.map_cons, he] at hh
      have hu := below_two (t.map σ)
      rw [List.length_map] at hu
      omega

noncomputable section

private def digits (n : ℕ) := (represent n).choose

private lemma digits_spec (n : ℕ) : Canonical (digits n) ∧ value (digits n) = n :=
  (represent n).choose_spec

private def orbit (n : ℕ) : Set ℕ :=
  {m | ∃ σ : Equiv.Perm Digit, Canonical ((digits n).map σ) ∧ m = value ((digits n).map σ)}

/-- The actual minimum in A373712. -/
def a (n : ℕ) := sInf (orbit n)

/-- Minimum number of places in either representation, allowing padded words. -/
def ordinaryLength (n : ℕ) := sInf {k | ∃ w : Word, w.length = k ∧ value w = n}
def balancedLength (n : ℕ) := sInf {k | ∃ w : Word, w.length = k ∧ balanced w = (n : ℤ)}

private lemma width (n : ℕ) : ordinaryLength n = (digits n).length := by
  obtain ⟨hc, he⟩ := digits_spec n
  have hm : (digits n).length ∈ {k | ∃ w : Word, w.length = k ∧ value w = n} :=
    ⟨digits n, rfl, he⟩
  refine le_antisymm (Nat.sInf_le hm) ?_
  obtain ⟨u, hu, hv⟩ := Nat.sInf_mem (Set.nonempty_of_mem hm)
  by_contra! h
  have h' := leading hc (j := u.length) (by rw [hu]; exact h)
  have := bound u
  omega

private lemma exists_balanced (n : ℕ) :
    {k | ∃ w : Word, w.length = k ∧ balanced w = (n : ℤ)}.Nonempty :=
  ⟨2 * n, (fits n (2 * n)).mpr
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))⟩

/-- Exactly the integers of equal ordinary and balanced ternary length are fixed. -/
theorem fixed_points (n : ℕ) : a n = n ↔ ordinaryLength n = balancedLength n := by
  obtain ⟨hc, he⟩ := digits_spec n
  have hm : n ∈ orbit n := ⟨Equiv.refl _, by simpa using hc, by simpa using he.symm⟩
  have hfix : a n = n ↔ Fixed (digits n) := by
    constructor
    · intro h σ hs
      exact (he.trans h.symm).le.trans (Nat.sInf_le (s := orbit n) ⟨σ, hs, rfl⟩)
    · intro h
      refine le_antisymm (Nat.sInf_le hm) ?_
      obtain ⟨σ, hs, hv⟩ := Nat.sInf_mem (Set.nonempty_of_mem hm)
      exact he.symm.le.trans ((h σ hs).trans hv.symm.le)
  rw [hfix, fixed_iff hc, width, SameLength, he]
  constructor
  · intro h
    exact le_antisymm (h.2 (Nat.sInf_mem (exists_balanced n))) (Nat.sInf_le h.1)
  · intro h
    rw [h]
    exact ⟨Nat.sInf_mem (exists_balanced n), fun _ hk => Nat.sInf_le hk⟩

end

end TernaryOrbits
