import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

namespace A363170

/-- The positive powerful integers, including 1. -/
def Powerful (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p

private theorem factorization_square_cube (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a ^ 2 * b ^ 3).factorization p = 2 * a.factorization p + 3 * b.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow, Nat.factorization_pow]
  simp

theorem powerful_square_cube (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Powerful (a ^ 2 * b ^ 3) := by
  refine ⟨by positivity, ?_⟩
  intro p hp
  have hn : (a ^ 2 * b ^ 3).factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  rw [factorization_square_cube a b ha hb] at hn ⊢
  omega

private theorem prod_pos_of_le_factorization {n : ℕ} {f : ℕ →₀ ℕ}
    (hf : f ≤ n.factorization) : 0 < f.prod (· ^ ·) := by
  unfold Finsupp.prod
  refine Finset.prod_pos ?_
  intro p hp
  have hp' : p ∈ n.primeFactors :=
    Nat.support_factorization n ▸ Finsupp.support_mono hf hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp').pos _

theorem exists_square_cube {n : ℕ} (hn : Powerful n) :
    ∃ a b : ℕ, 0 < a ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  let af := n.factorization.mapRange (fun e => e / 2 - e % 2) (by rfl)
  let bf := n.factorization.mapRange (fun e => e % 2) (by rfl)
  have haf (p : ℕ) : af p = n.factorization p / 2 - n.factorization p % 2 := rfl
  have hbf (p : ℕ) : bf p = n.factorization p % 2 := rfl
  have hale : af ≤ n.factorization := by
    intro p
    rw [haf]
    omega
  have hble : bf ≤ n.factorization := by
    intro p
    rw [hbf]
    omega
  let a := af.prod (· ^ ·)
  let b := bf.prod (· ^ ·)
  have ha : 0 < a := prod_pos_of_le_factorization hale
  have hb : 0 < b := prod_pos_of_le_factorization hble
  have hafac : a.factorization = af := Nat.factorization_prod_pow_eq_self_of_le_factorization hale
  have hbfac : b.factorization = bf := Nat.factorization_prod_pow_eq_self_of_le_factorization hble
  refine ⟨a, b, ha, Nat.squarefree_of_factorization_le_one hb.ne' ?_, ?_⟩
  · intro p
    rw [hbfac, hbf]
    omega
  · refine Nat.eq_of_factorization_eq hn.1.ne' (by positivity) ?_
    intro p
    rw [factorization_square_cube a b ha hb, hafac, hbfac, haf, hbf]
    have hlarge : n.factorization p = 0 ∨ 2 ≤ n.factorization p := by
      by_cases hz : n.factorization p = 0
      · exact Or.inl hz
      · exact Or.inr (hn.2 p (by simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hz))
    omega

theorem square_cube_unique {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hb : Squarefree b) (hd : Squarefree d) (h : a ^ 2 * b ^ 3 = c ^ 2 * d ^ 3) :
    a = c ∧ b = d := by
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hfac (p : ℕ) :
      2 * a.factorization p + 3 * b.factorization p =
        2 * c.factorization p + 3 * d.factorization p := by
    rw [← factorization_square_cube _ _ ha hbpos, ← factorization_square_cube _ _ hc hdpos, h]
  have hbf (p : ℕ) : b.factorization p = d.factorization p := by
    have hb' := hb.natFactorization_le_one p
    have hd' := hd.natFactorization_le_one p
    have he := hfac p
    omega
  refine ⟨Nat.eq_of_factorization_eq ha.ne' hc.ne' ?_, Nat.eq_of_factorization_eq hb.ne_zero hd.ne_zero hbf⟩
  intro p
  have he := hfac p
  rw [hbf p] at he
  omega


/-- The number of powerful integers through a given cutoff, with 1 included. -/
noncomputable def powerfulCount (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter Powerful).card

theorem powerfulCount_eq_sum (X : ℕ) :
    powerfulCount X =
      ∑ b ∈ (Finset.Icc 1 X).filter Squarefree, Nat.sqrt (X / b ^ 3) := by
  classical
  let bases := (Finset.Icc 1 X).filter Squarefree
  let grid := bases.sigma (fun b => Finset.Icc 1 (Nat.sqrt (X / b ^ 3)))
  let value (x : Σ _ : ℕ, ℕ) := x.2 ^ 2 * x.1 ^ 3
  have hmem (x : Σ _ : ℕ, ℕ) :
      x ∈ grid ↔ 0 < x.2 ∧ Squarefree x.1 ∧ value x ≤ X := by
    dsimp [grid, bases, value]
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.one_le_iff_ne_zero]
    constructor
    · rintro ⟨⟨⟨hb, -⟩, hsq⟩, ha, hbound⟩
      have hbpos : 0 < x.1 ^ 3 := pow_pos (Nat.pos_of_ne_zero hb) _
      exact ⟨Nat.pos_of_ne_zero ha, hsq,
        (Nat.le_div_iff_mul_le hbpos).mp (Nat.le_sqrt'.mp hbound)⟩
    · rintro ⟨ha, hsq, hbound⟩
      have hb := Nat.pos_of_ne_zero hsq.ne_zero
      have hble : x.1 ≤ X :=
        (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
          ((Nat.le_mul_of_pos_left _ (pow_pos ha 2)).trans hbound)
      exact ⟨⟨⟨hsq.ne_zero, hble⟩, hsq⟩, ha.ne',
        Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (pow_pos hb 3)).mpr hbound)⟩
  have himage : grid.image value = (Finset.Icc 1 X).filter Powerful := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (hmem x).mp hx with ⟨ha, hsq, hbound⟩
      have hs := powerful_square_cube x.2 x.1 ha (Nat.pos_of_ne_zero hsq.ne_zero)
      exact ⟨⟨hs.1, hbound⟩, hs⟩
    · rintro ⟨⟨-, hbound⟩, hn⟩
      rcases exists_square_cube hn with ⟨a, b, ha, hsq, rfl⟩
      exact ⟨⟨b, a⟩, (hmem ⟨b, a⟩).mpr ⟨ha, hsq, hbound⟩, rfl⟩
  have hinj : Set.InjOn value (↑grid : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy hxy
    rcases x with ⟨b, a⟩
    rcases y with ⟨d, c⟩
    obtain ⟨ha, hb, -⟩ := (hmem ⟨b, a⟩).mp hx
    obtain ⟨hc, hd, -⟩ := (hmem ⟨d, c⟩).mp hy
    obtain ⟨rfl, rfl⟩ := square_cube_unique ha hc hb hd hxy
    rfl
  unfold powerfulCount
  rw [← himage, Finset.card_image_of_injOn hinj]
  simp [grid, bases, Finset.card_sigma]

end A363170

#print axioms A363170.exists_square_cube
#print axioms A363170.square_cube_unique

#print axioms A363170.powerfulCount_eq_sum
