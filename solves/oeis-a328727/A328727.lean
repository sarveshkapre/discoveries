import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination

/-!
# Gaps between integers without adjacent nonzero digits

Classify every adjacent pair in every base b ≥ 2 by the trailing zeros and
first nonzero digit of its right endpoint. Prove that every gap in the
formula occurs. The ternary specialization is Sigrist's A328727 observation.
-/

namespace DigitGaps

variable {b x y u v r : ℕ}

/-- Consecutive digits at every position, including the implicit leading zeros. -/
def Valid (b n : ℕ) : Prop :=
  ∀ i : ℕ, n / b ^ i % b = 0 ∨ n / b ^ (i + 1) % b = 0

structure Adjacent (b x y : ℕ) : Prop where
  left : Valid b x
  right : Valid b y
  lt : x < y
  empty : ∀ z, x < z → z < y → ¬ Valid b z

/-- Last possible low digit under the prefix u. -/
def cap (b u : ℕ) := if u % b = 0 then b - 1 else 0

def top (b u : ℕ) := b * u + cap b u

lemma cap_lt (hb : 1 < b) (u : ℕ) : cap b u < b := by
  unfold cap
  split <;> omega

lemma cut (hb : 1 < b) : Valid b x ↔ Valid b (x / b) ∧ x % b ≤ cap b (x / b) := by
  have hu := Nat.mod_lt x (by omega : 0 < b)
  have h (i : ℕ) : x / b / b ^ i = x / b ^ (i + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ']
  constructor
  · intro hx
    refine ⟨fun i => ?_, ?_⟩
    · rw [h, h]
      exact hx (i + 1)
    · have h₀ := hx 0
      simp only [pow_zero, Nat.div_one, Nat.zero_add, pow_one] at h₀
      unfold cap
      split <;> omega
  · rintro ⟨hx, hd⟩ (_ | i)
    · simp only [pow_zero, Nat.div_one, Nat.zero_add, pow_one]
      unfold cap at hd
      split at hd <;> omega
    · simpa only [h] using hx i

lemma block (hb : 1 < b) (hu : Valid b u) (hr : r ≤ cap b u) :
    Valid b (b * u + r) := by
  have h := hr.trans_lt (cap_lt hb u)
  rw [cut hb, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt h,
    add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  exact ⟨hu, hr⟩

lemma first (hb : 1 < b) (hu : Valid b u) : Valid b (b * u) := by
  simpa using block hb hu (Nat.zero_le _)

lemma last (hb : 1 < b) (hu : Valid b u) : Valid b (top b u) := block hb hu le_rfl

lemma last_div (hb : 1 < b) (u : ℕ) : top b u / b = u := by
  rw [top, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt (cap_lt hb u), add_zero]

lemma last_mod (hb : 1 < b) (u : ℕ) : top b u % b = cap b u := by
  rw [top, Nat.mul_add_mod, Nat.mod_eq_of_lt (cap_lt hb _)]

lemma in_block (hb : 1 < b) (hx : Valid b x) :
    b * (x / b) ≤ x ∧ x ≤ top b (x / b) := by
  have hr := ((cut hb).mp hx).2
  have he := Nat.div_add_mod x b
  unfold top
  omega

lemma before (hb : 1 < b) (h : u < v) : top b u < b * v := by
  have ht := Nat.mul_le_mul_left b h
  rw [Nat.mul_succ] at ht
  have := cap_lt hb u
  unfold top
  omega

/-- The only adjacency across two different blocks is last-to-first between
adjacent prefixes. -/
lemma descend (hb : 1 < b) (h : Adjacent b x y) (hd : x / b < y / b) :
    Adjacent b (x / b) (y / b) ∧ x = top b (x / b) ∧ y = b * (y / b) := by
  have hx := ((cut hb).mp h.left).1
  have hy := ((cut hb).mp h.right).1
  have h₁ := (in_block hb h.left).2
  have h₂ := (in_block hb h.right).1
  have hm := before hb hd
  refine ⟨⟨hx, hy, hd, ?_⟩, h₁.eq_or_lt.resolve_right ?_,
    (h₂.eq_or_lt.resolve_right ?_).symm⟩
  · intro z hz hz' hv
    have l := before hb hz
    have r := Nat.mul_lt_mul_of_pos_left hz' (by omega : 0 < b)
    exact h.empty (b * z) (by omega) (by omega) (first hb hv)
  · exact fun ht => h.empty _ ht (hm.trans_le h₂) (last hb hx)
  · exact fun ht => h.empty _ (h₁.trans_lt hm) ht (first hb hy)

lemma lift_pair (hb : 1 < b) (h : Adjacent b u v) : Adjacent b (top b u) (b * v) := by
  refine ⟨last hb h.left, first hb h.right, before hb h.lt, ?_⟩
  intro z h₁ h₂ hz
  have hl := Nat.div_le_div_right (c := b) h₁.le
  rw [last_div hb] at hl
  have hu : u < z / b := hl.lt_of_ne fun he => by
    rw [he] at h₁
    exact h₁.not_ge (in_block hb hz).2
  rw [mul_comm] at h₂
  have hv := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr h₂
  exact h.empty _ hu hv ((cut hb).mp hz).1

/-- Inside one block the allowed last digits form an initial segment. -/
lemma inside (hb : 1 < b) (h : Adjacent b x y) (he : x / b = y / b) :
    y = x + 1 ∧ (x % b = 0 ↔ y % b = 1) ∧ y % b ≠ 0 := by
  have ht := h.lt
  have hu := Nat.div_add_mod x b
  have hv := Nat.div_add_mod y b
  rw [he] at hu
  have hd := ((cut hb).mp h.right).2
  have hr : Valid b (x + 1) := by
    rw [show x + 1 = b * (y / b) + (x % b + 1) by omega]
    exact block hb ((cut hb).mp h.right).1 (by omega)
  have : ¬ x + 1 < y := fun hh => h.empty (x + 1) (by omega) hh hr
  omega

/-- Gap size and a tag remembering whether the new block will end at digit zero. -/
structure Label (b x y n : ℕ) : Prop where
  tag : x % b = 0 ↔ n % 2 = 0
  size : (b + 1) * (y - x) = b ^ n + (if n % 2 = 0 then b else 1)

lemma lift_label {n : ℕ} (hb : 1 < b) (h : Adjacent b u v) (g : Label b u v n) :
    Label b (top b u) (b * v) (n + 1) := by
  have ht := g.tag
  have he := g.size
  have hl := before hb h.lt
  constructor
  · rw [last_mod hb]
    unfold cap
    split <;> omega
  · rw [pow_succ']
    have hv := h.lt.le
    unfold top cap at hl ⊢
    by_cases hp : n % 2 = 0
    · rw [if_pos (ht.mpr hp)] at hl ⊢
      rw [if_neg (by omega : (n + 1) % 2 ≠ 0)]
      rw [if_pos hp] at he
      have hb' : 1 ≤ b := by omega
      zify [hl.le, hv, hb'] at he ⊢
      linear_combination (b : ℤ) * he
    · rw [if_neg (mt ht.mp hp), Nat.add_zero] at hl ⊢
      rw [if_pos (by omega : (n + 1) % 2 = 0)]
      rw [if_neg hp] at he
      rw [Nat.add_zero (b * u), ← Nat.mul_sub_left_distrib]
      zify [hv] at he ⊢
      linear_combination (b : ℤ) * he

/-- Delete trailing zeros from the right endpoint. Its first remaining digit
selects the exponent k (digit one) or k + 1 (a higher digit). -/
theorem classify (hb : 1 < b) (h : Adjacent b x y) :
    ∃ k z : ℕ, y = b ^ k * z ∧ z % b ≠ 0 ∧
      Label b x y (k + if z % b = 1 then 0 else 1) := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    rcases (Nat.div_le_div_right (c := b) h.lt.le).eq_or_lt with he | hd
    · obtain ⟨hy, ht, hn⟩ := inside hb h he
      refine ⟨0, y, by simp, hn, ?_⟩
      have : y - x = 1 := by omega
      by_cases hh : y % b = 1
      · rw [if_pos hh]
        exact ⟨by omega, by simp [this, add_comm]⟩
      · rw [if_neg hh]
        exact ⟨by omega, by simp [this]⟩
    · obtain ⟨h', hx, hy⟩ := descend hb h hd
      obtain ⟨k, z, he, hn, g⟩ := ih (y / b)
        (Nat.div_lt_self (by have := h.lt; omega) hb) h'
      refine ⟨k + 1, z, ?_, hn, ?_⟩
      · calc
          y = b * (y / b) := hy
          _ = b * (b ^ k * z) := by rw [he]
          _ = _ := by rw [pow_succ', mul_assoc]
      · have e := lift_label hb h' g
        rw [show k + 1 + (if z % b = 1 then 0 else 1) =
            (k + if z % b = 1 then 0 else 1) + 1 by omega]
        rwa [← hx, ← hy] at e

/-- All exponents occur already on the gaps immediately before powers of b. -/
theorem occurs (hb : 1 < b) (n : ℕ) :
    ∃ x, Adjacent b x (b ^ n) ∧ Label b x (b ^ n) n := by
  induction n with
  | zero =>
    have h₀ : Valid b 0 := by simp [Valid]
    have h₁ : Valid b 1 := by
      rw [cut hb, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, cap, Nat.zero_mod, if_pos rfl]
      exact ⟨h₀, by omega⟩
    rw [pow_zero]
    exact ⟨0, ⟨h₀, h₁, by decide, fun z h h' => by omega⟩, by simp, by simp [add_comm]⟩
  | succ n ih =>
    obtain ⟨x, h, g⟩ := ih
    rw [pow_succ']
    exact ⟨_, lift_pair hb h, lift_label hb h g⟩

/-- Equality of the sets of values, without a multiplicity convention. -/
theorem spectrum (hb : 1 < b) (m : ℕ) :
    (∃ x y, Adjacent b x y ∧ y - x = m) ↔
    ∃ n : ℕ, (b + 1) * m = b ^ n + (if n % 2 = 0 then b else 1) := by
  constructor
  · rintro ⟨x, y, h, rfl⟩
    obtain ⟨_, _, _, _, g⟩ := classify hb h
    exact ⟨_, g.size⟩
  · rintro ⟨n, he⟩
    obtain ⟨x, h, g⟩ := occurs hb n
    exact ⟨x, _, h, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (g.size.trans he.symm)⟩

/-- A328727 has precisely the values of Barry's A122983 as its successive gaps. -/
theorem ternary (m : ℕ) :
    (∃ x y, Adjacent 3 x y ∧ y - x = m) ↔
    ∃ n : ℕ, 4 * (m : ℤ) = 2 + (-1 : ℤ) ^ n + 3 ^ n := by
  rw [spectrum (by decide : 1 < 3)]
  apply exists_congr
  intro n
  by_cases h : n % 2 = 0
  · rw [if_pos h, (Nat.even_iff.mpr h).neg_one_pow]
    zify
    omega
  · rw [if_neg h, (Nat.odd_iff.mpr (show n % 2 = 1 by omega)).neg_one_pow]
    zify
    omega

end DigitGaps
