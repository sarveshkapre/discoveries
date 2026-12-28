import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Counting with divisors (MathOverflow 506717)

A signed dissection at N ≡ 3 (mod 4). Only finite sums occur.
The changes of variables use a second family with both z and w even.
-/

namespace OddDivisors

open Finset
open scoped Classical

variable {N a b c d i : ℕ}

/-- s = 1 and s = 3 are the two sets in the question, with N = 4r - 1. -/
def L (N s : ℕ) := {p : ℕ × ℕ × ℕ × ℕ //
  let (u, v, a, b) := p
  0 < u ∧ 0 < v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧
    N = u * v + u * (4 * a + s) + v * (4 * b + s)}

/-- The expression on the divisor side, with integer subtraction. -/
def divisorSum (N : ℕ) : ℤ :=
  (∑ d ∈ N.divisors with d % 4 = 3, (((d + 1) / 2 : ℕ) : ℤ)) -
  ∑ d ∈ N.divisors with d % 4 = 1, (((d + 1) / 2 : ℕ) : ℤ)

/-- We use χ only on odd arguments. -/
def χ (a : ℕ) : ℤ := if a % 4 = 1 then 1 else -1

private theorem opposite (h : (a * b) % 4 = 3) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ χ a = -χ b := by
  rw [Nat.mul_mod] at h
  unfold χ
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with e | e | e | e <;>
    rw [e] at h <;> split_ifs <;> omega

private theorem two_even (ha : a % 2 = 0) (hb : b % 2 = 0) : (a * b) % 4 = 0 := by
  rw [Nat.mul_mod]
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 2) with e | e <;> rw [e] <;> omega

/-- The linear equation forces the two odd residuals into one class
    modulo four. This is why both a and b use the same offset s. -/
private theorem same_class (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 0)
    (hd : d % 2 = 1) (h : (a * b + c * d) % 4 = 3) (hlt : a < c) :
    (c - a) % 4 = b % 4 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod c] at h
  rcases (by omega : a % 4 = 1 ∨ a % 4 = 3) with e | e <;>
    rcases (by omega : c % 4 = 0 ∨ c % 4 = 2) with f | f <;>
    rw [e, f] at h <;> omega

@[ext] structure Quad where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  deriving DecidableEq

namespace Quad

structure Good (N parity : ℕ) (p : Quad) : Prop where
  ox : p.x % 2 = 1
  oy : p.y % 2 = 1
  ez : p.z % 2 = 0
  pw : p.w % 2 = parity
  pz : 0 < p.z
  pos : 0 < p.w
  eq : p.x * p.y + p.z * p.w = N

variable {p : Quad} {s : ℕ}

/-- The box bound is redundant by membership. -/
private def box (N : ℕ) : Finset Quad :=
  let B := range (N + 1)
  (B ×ˢ B ×ˢ B ×ˢ B).image fun r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩

noncomputable def pool (N s : ℕ) := (box N).filter (Good N s)

theorem mem_pool : p ∈ pool N s ↔ Good N s p := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have hx := h.ox
  have hy := h.oy
  have he := h.eq
  have h₁ := Nat.le_mul_of_pos_right p.x (by omega : 0 < p.y)
  have h₂ := Nat.le_mul_of_pos_left p.y (by omega : 0 < p.x)
  have h₃ := Nat.le_mul_of_pos_right p.z h.pos
  have h₄ := Nat.le_mul_of_pos_left p.w h.pz
  refine mem_image.mpr ⟨(p.x, p.y, p.z, p.w), ?_, rfl⟩
  simp only [mem_product, mem_range]
  omega

noncomputable def main (N : ℕ) := (pool N 1).filter fun p => p.x < p.z

private theorem main_class (hN : N % 4 = 3) (hp : p ∈ main N) :
    (p.z - p.x) % 4 = p.y % 4 := by
  obtain ⟨hm, hlt⟩ := mem_filter.mp hp
  have h := mem_pool.mp hm
  exact same_class h.ox h.oy h.ez h.pw (by rw [h.eq, hN]) hlt

end Quad

open Quad

/-! ## Recovering the original parameters -/

private noncomputable def sectionOf (N i : ℕ) := (main N).filter fun p => p.y % 4 = i

private noncomputable def toSection (N i : ℕ) (hi : i = 1 ∨ i = 3) :
    L N i → ↥(sectionOf N i) := by
  rintro ⟨⟨u, v, a, b⟩, hh⟩
  refine ⟨⟨v, 4 * b + i, v + (4 * a + i), u⟩, mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_pool.mpr ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨hu, hv, ho, ho', hN⟩ := hh
    constructor <;> dsimp only
    · exact ho'
    · omega
    · omega
    · exact ho
    · omega
    · exact hu
    · rw [hN]; ring
  · dsimp only
    omega
  · dsimp only
    omega

private noncomputable def fromSection (N i : ℕ) (hN : N % 4 = 3) :
    ↥(sectionOf N i) → L N i := by
  rintro ⟨p, hp⟩
  refine ⟨(p.w, p.x, (p.z - p.x) / 4, p.y / 4), ?_⟩
  obtain ⟨hm, hi⟩ := mem_filter.mp hp
  have he := Quad.main_class hN hm
  obtain ⟨hg, hlt⟩ := mem_filter.mp hm
  have h := mem_pool.mp hg
  have hx := h.ox
  refine ⟨h.pos, by omega, h.pw, hx, ?_⟩
  rw [show 4 * (p.y / 4) + i = p.y by omega, ← Nat.mul_add,
    show p.x + (4 * ((p.z - p.x) / 4) + i) = p.z by omega, Nat.mul_comm p.w, add_comm, h.eq]

private noncomputable def sectionEquiv (hN : N % 4 = 3) (hi : i = 1 ∨ i = 3) :
    L N i ≃ ↥(sectionOf N i) :=
  { toFun := toSection N i hi
    invFun := fromSection N i hN
    left_inv := by
      rintro ⟨⟨u, v, a, b⟩, h⟩
      apply Subtype.ext
      change (u, v, (v + (4 * a + i) - v) / 4, (4 * b + i) / 4) = (u, v, a, b)
      simp only [Prod.mk.injEq]
      exact ⟨trivial, trivial, by omega, by omega⟩
    right_inv := by
      rintro ⟨p, hp⟩
      have hx := (mem_filter.mp hp).2
      have hm := (mem_filter.mp hp).1
      have he := Quad.main_class hN hm
      have hlt := (mem_filter.mp hm).2
      apply Subtype.ext
      change (⟨p.x, 4 * (p.y / 4) + i, p.x + (4 * ((p.z - p.x) / 4) + i), p.w⟩ : Quad) = p
      apply Quad.ext <;> dsimp only <;> omega }

/-- Each literal system is finite, with no a priori cutoff in L. -/
theorem finite_L (hN : N % 4 = 3) (hi : i = 1 ∨ i = 3) : Finite (L N i) :=
  Finite.of_equiv _ (sectionEquiv hN hi).symm

private theorem size_section (hN : N % 4 = 3) (hi : i = 1 ∨ i = 3) :
    Nat.card (L N i) = (sectionOf N i).card := by
  rw [Nat.card_congr (sectionEquiv hN hi), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem signed_count (hN : N % 4 = 3) :
    (Nat.card (L N 1) : ℤ) - Nat.card (L N 3) = ∑ p ∈ main N, χ p.y := by
  rw [size_section hN (.inl rfl), size_section hN (.inr rfl)]
  unfold sectionOf
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  have hy := (mem_pool.mp (mem_filter.mp hp).1).oy
  unfold χ
  split_ifs <;> omega

/-! ## The part with y > w cancels in pairs -/

private def turn (p : Quad) : Quad := ⟨p.w, p.x + p.z, p.y - p.w, p.x⟩

private theorem turn_good {p : Quad} (h : Good N 1 p) (hw : p.w < p.y) :
    Good N 1 (turn p) ∧ (turn p).w < (turn p).y := by
  obtain ⟨hx, hy, hz, ho, hp, _, he⟩ := h
  refine ⟨?_, by dsimp [turn]; omega⟩
  constructor <;> dsimp [turn] <;> try omega
  have eq : p.w * (p.x + p.z) + (p.y - p.w) * p.x =
      p.x * ((p.y - p.w) + p.w) + p.z * p.w := by ring
  rwa [eq, Nat.sub_add_cancel hw.le]

private theorem turn_sign (hN : N % 4 = 3) {p : Quad} (h : Good N 1 p) (hw : p.w < p.y) :
    χ p.y = -χ (turn p).y := by
  have he : p.y * (p.x + p.z) = N + p.z * (p.y - p.w) := by
    rw [← h.eq, add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hw.le]
    ring
  have hy := h.oy
  have ho := h.pw
  have hmod : (p.y * (p.x + p.z)) % 4 = 3 := by
    rw [he, Nat.add_mod, hN, two_even h.ez (by omega)]
  exact (opposite hmod).2.2

theorem cancel_above (hN : N % 4 = 3) :
    (∑ p ∈ pool N 1 with p.w < p.y, χ p.y) = 0 := by
  let B := (pool N 1).filter fun p => p.w < p.y
  have ht (p) (hp : p ∈ B) : turn p ∈ B := by
    obtain ⟨hm, hw⟩ := mem_filter.mp hp
    obtain ⟨hg, hw'⟩ := turn_good (mem_pool.mp hm) hw
    exact mem_filter.mpr ⟨mem_pool.mpr hg, hw'⟩
  have hinv (p) (hp : p ∈ B) : turn (turn p) = p := by
    have hw := (mem_filter.mp hp).2
    simp [turn, Nat.add_sub_of_le hw.le]
  have e : (∑ p ∈ B, χ p.y) = ∑ p ∈ B, -χ p.y := by
    apply sum_nbij' turn turn ht ht hinv hinv
    intro p hp
    obtain ⟨hm, hw⟩ := mem_filter.mp hp
    exact turn_sign hN (mem_pool.mp hm) hw
  rw [sum_neg_distrib] at e
  change (∑ p ∈ B, χ p.y) = 0
  omega

/-! ## Two shears onto the even family -/

private theorem even_sign (hN : N % 4 = 3) {p : Quad} (h : Good N 0 p) :
    χ p.x = -χ p.y := by
  rw [← h.eq, Nat.add_mod, two_even h.ez h.pw, Nat.add_zero, Nat.mod_mod] at hN
  exact (opposite hN).2.2

private def swap (p : Quad) : Quad := ⟨p.y, p.x, p.z, p.w⟩

private theorem cancel_even (hN : N % 4 = 3) : (∑ p ∈ pool N 0, χ p.y) = 0 := by
  have hf (p) (hp : p ∈ pool N 0) : swap p ∈ pool N 0 := by
    have h := mem_pool.mp hp
    exact mem_pool.mpr ⟨h.oy, h.ox, h.ez, h.pw, h.pz, h.pos, by
      dsimp [swap]; rw [Nat.mul_comm, h.eq]⟩
  have he : (∑ p ∈ pool N 0, χ p.y) = ∑ p ∈ pool N 0, -χ p.y := by
    apply sum_nbij' swap swap hf hf (by intros; rfl) (by intros; rfl)
    intro p hp
    change χ p.y = -χ p.x
    rw [even_sign hN (mem_pool.mp hp), neg_neg]
  rw [sum_neg_distrib] at he
  omega

private def shear (p : Quad) : Quad := ⟨p.x - p.z, p.y, p.z, p.w + p.y⟩
private def unshear (p : Quad) : Quad := ⟨p.x + p.z, p.y, p.z, p.w - p.y⟩

private theorem shear_eq (N : ℕ) :
    (∑ p ∈ pool N 1 with ¬p.x < p.z, χ p.y) =
      ∑ p ∈ pool N 0 with p.y < p.w, χ p.y := by
  apply sum_nbij' shear unshear
  · intro p hp
    obtain ⟨hm, hxz⟩ := mem_filter.mp hp
    obtain ⟨hx, hy, hz, ho, h₁, h₂, he⟩ := mem_pool.mp hm
    refine mem_filter.mpr ⟨mem_pool.mpr ?_, by dsimp [shear]; omega⟩
    constructor <;> dsimp [shear] <;> try omega
    have eq : (p.x - p.z) * p.y + p.z * (p.w + p.y) =
        ((p.x - p.z) + p.z) * p.y + p.z * p.w := by ring
    rwa [eq, Nat.sub_add_cancel (by omega : p.z ≤ p.x)]
  · intro p hp
    obtain ⟨hm, hyw⟩ := mem_filter.mp hp
    obtain ⟨hx, hy, hz, ho, h₁, h₂, he⟩ := mem_pool.mp hm
    refine mem_filter.mpr ⟨mem_pool.mpr ?_, by dsimp [unshear]; omega⟩
    constructor <;> dsimp [unshear] <;> try omega
    rw [Nat.add_mul, add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hyw.le, he]
  · intro p hp
    have hxz := (mem_filter.mp hp).2
    simp [unshear, shear, Nat.sub_add_cancel (by omega : p.z ≤ p.x)]
  · intro p hp
    have hyw := (mem_filter.mp hp).2
    simp [unshear, shear, Nat.sub_add_cancel hyw.le]
  · intros; rfl

private def cross (p : Quad) : Quad := ⟨p.y, p.x + p.z, p.w - p.y, p.z⟩
private def uncross (p : Quad) : Quad := ⟨p.y - p.w, p.x, p.w, p.z + p.x⟩

private theorem cross_good {p : Quad} (h : Good N 1 p) (hyw : p.y < p.w) :
    Good N 0 (cross p) := by
  obtain ⟨hx, hy, hz, ho, h₁, h₂, he⟩ := h
  constructor <;> dsimp [cross] <;> try omega
  have eq : p.y * (p.x + p.z) + (p.w - p.y) * p.z =
      p.x * p.y + p.z * (p.y + (p.w - p.y)) := by ring
  rwa [eq, Nat.add_sub_of_le hyw.le]

private theorem cross_eq (hN : N % 4 = 3) :
    (∑ p ∈ pool N 1 with p.y < p.w, χ p.y) =
      ∑ p ∈ pool N 0 with ¬p.y < p.w, -χ p.y := by
  apply sum_nbij' cross uncross
  · intro p hp
    obtain ⟨hm, hyw⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_pool.mpr (cross_good (mem_pool.mp hm) hyw), by dsimp [cross]; omega⟩
  · intro p hp
    obtain ⟨hm, hyw⟩ := mem_filter.mp hp
    obtain ⟨hx, hy, hz, ho, h₁, h₂, he⟩ := mem_pool.mp hm
    refine mem_filter.mpr ⟨mem_pool.mpr ?_, by dsimp [uncross]; omega⟩
    constructor <;> dsimp [uncross] <;> try omega
    have eq : (p.y - p.w) * p.x + p.w * (p.z + p.x) =
        p.x * ((p.y - p.w) + p.w) + p.z * p.w := by ring
    rwa [eq, Nat.sub_add_cancel (by omega : p.w ≤ p.y)]
  · intro p hp
    have hyw := (mem_filter.mp hp).2
    simp [cross, uncross, Nat.sub_add_cancel hyw.le]
  · intro p hp
    have hyw := (mem_filter.mp hp).2
    simp [cross, uncross, Nat.sub_add_cancel (by omega : p.w ≤ p.y)]
  · intro p hp
    obtain ⟨hm, hyw⟩ := mem_filter.mp hp
    exact even_sign hN (cross_good (mem_pool.mp hm) hyw)

theorem diagonal (hN : N % 4 = 3) :
    (∑ p ∈ main N, χ p.y) = ∑ p ∈ pool N 1 with p.y = p.w, χ p.y := by
  have h₀ := sum_filter_add_sum_filter_not (pool N 0) (fun p => p.y < p.w) (fun p => χ p.y)
  rw [cancel_even hN] at h₀
  have h₁ := sum_filter_add_sum_filter_not (pool N 1) (fun p => p.x < p.z) (fun p => χ p.y)
  rw [shear_eq] at h₁
  have h₂ := sum_filter_add_sum_filter_not (pool N 1) (fun p => p.y < p.w) (fun p => χ p.y)
  rw [cross_eq hN, sum_neg_distrib] at h₂
  have h₃ := sum_filter_add_sum_filter_not ((pool N 1).filter fun p => ¬p.y < p.w)
    (fun p => p.w < p.y) (fun p => χ p.y)
  simp only [filter_filter,
    show ∀ p : Quad, (¬p.y < p.w ∧ p.w < p.y) ↔ p.w < p.y by intro; omega,
    show ∀ p : Quad, (¬p.y < p.w ∧ ¬p.w < p.y) ↔ p.y = p.w by intro; omega,
    cancel_above hN] at h₃
  unfold main
  omega

/-! ## Reading the diagonal as a divisor sum -/

private theorem paired (hN : N % 4 = 3) (hd : d ∈ N.divisors) :
    d % 2 = 1 ∧ N / d % 2 = 1 ∧ χ d = -χ (N / d) := by
  apply opposite
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hN]

private abbrev Index := (_ : ℕ) × ℕ

private def chooseSplit (N : ℕ) (a : Index) : Quad :=
  ⟨a.1 - (2 * a.2 + 2), N / a.1, 2 * a.2 + 2, N / a.1⟩

private def recover (p : Quad) : Index := ⟨p.x + p.z, p.z / 2 - 1⟩

private theorem factor {p : Quad} (h : Good N 1 p) (he : p.y = p.w) :
    (p.x + p.z) * p.y = N := by
  rw [Nat.add_mul, show p.z * p.y = p.z * p.w by rw [he], h.eq]

private theorem split_sum (hN : N % 4 = 3) :
    (∑ p ∈ pool N 1 with p.y = p.w, χ p.y) =
      ∑ d ∈ N.divisors, (↑(d / 2) : ℤ) * χ (N / d) := by
  let S := N.divisors.sigma (fun d => range (d / 2))
  have he : (∑ a ∈ S, χ (N / a.1)) = ∑ d ∈ N.divisors, (↑(d / 2) : ℤ) * χ (N / d) := by
    unfold S
    rw [sum_sigma]
    simp
  rw [← he]
  symm
  apply sum_nbij' (chooseSplit N) recover
  · rintro ⟨d, j⟩ hu
    obtain ⟨hd, hj⟩ := mem_sigma.mp hu
    have hm : d ∈ N.divisors := hd
    have hl : j < d / 2 := mem_range.mp hj
    obtain ⟨ho, hp, _⟩ := paired hN hm
    refine mem_filter.mpr ⟨mem_pool.mpr ?_, rfl⟩
    constructor <;> dsimp [chooseSplit] <;> try omega
    · by_contra hn
      rw [Nat.eq_zero_of_not_pos hn] at hp
      contradiction
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 * j + 2 ≤ d)]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)
  · intro p hp
    obtain ⟨hm, hh⟩ := mem_filter.mp hp
    have hg := mem_pool.mp hm
    have hx := hg.ox
    have hz := hg.ez
    have hpos := hg.pz
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr
      ⟨⟨p.y, (factor hg hh).symm⟩, by omega⟩, mem_range.mpr (by dsimp [recover]; omega)⟩
  · rintro ⟨d, j⟩ hu
    have hl : j < d / 2 := mem_range.mp (mem_sigma.mp hu).2
    dsimp [chooseSplit, recover]
    rw [Nat.sub_add_cancel (by omega : 2 * j + 2 ≤ d), show (2 * j + 2) / 2 - 1 = j by omega]
  · intro p hp
    obtain ⟨hm, hh⟩ := mem_filter.mp hp
    have hg := mem_pool.mp hm
    have hpz := hg.pz
    have hz := hg.ez
    have hdiv := Nat.div_eq_of_eq_mul_right (by omega) (factor hg hh).symm
    apply Quad.ext <;> dsimp [recover, chooseSplit] <;> omega
  · intros; rfl

private theorem char_sum (hN : N % 4 = 3) : (∑ d ∈ N.divisors, χ (N / d)) = 0 := by
  have he := N.sum_div_divisors χ
  have hn : (∑ d ∈ N.divisors, χ d) = ∑ d ∈ N.divisors, -χ (N / d) :=
    sum_congr rfl fun _ hd => (paired hN hd).2.2
  rw [sum_neg_distrib, he] at hn
  rw [he]
  have self_neg (x : ℤ) (e : x = -x) : x = 0 := by omega
  exact self_neg _ hn

private theorem evaluate (hN : N % 4 = 3) :
    (∑ d ∈ N.divisors, (↑(d / 2) : ℤ) * χ (N / d)) = divisorSum N := by
  rw [← add_zero (∑ d ∈ N.divisors, (↑(d / 2) : ℤ) * χ (N / d)), ← char_sum hN,
    ← sum_add_distrib, divisorSum, sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨ho, _, he⟩ := paired hN hd
  rw [show χ (N / d) = -χ d by omega]
  unfold χ
  split_ifs <;> simp <;> omega

/-- Amdeberhan's identity, including the +1 in each divisor weight. -/
theorem count (hN : N % 4 = 3) :
    (Nat.card (L N 1) : ℤ) - Nat.card (L N 3) = divisorSum N := by
  rw [signed_count hN, diagonal hN, split_sum hN, evaluate hN]

theorem amdeberhan (r : ℕ) (hr : 1 ≤ r) :
    (Nat.card (L (4 * r - 1) 1) : ℤ) - Nat.card (L (4 * r - 1) 3) = divisorSum (4 * r - 1) :=
  count (by omega)

end OddDivisors
