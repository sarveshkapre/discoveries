/- Necessary conditions for a root of order at least eight.
Credits and the exact scope of the result are in CREDITS.md. -/
import CommonRoot

open Polynomial PEqualNP.Outside.L_gct_234.SparseCubes
namespace BinomialOrder

private theorem last_active (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ)
    (hr : r ≠ 0) (hP : total s g ≠ 0) (h : 8 ≤ (total s g).rootMultiplicity r) :
    s 2 ≠ 0 := by
  intro he
  have e := rootMultiplicity_lt_support_card r hr _ hP
  have card : (total s g).support.card ≤ 8 := by
    have a := (support_C_mul_card_le (s 0) _).trans (support_cube_le_four (g 0))
    have b := (support_C_mul_card_le (s 1) _).trans (support_cube_le_four (g 1))
    simp only [total, Fin.sum_univ_three, he, map_zero, zero_mul, add_zero]
    exact (support_add_card_le _ _).trans (Nat.add_le_add a b)
  omega

private theorem last_nonzero (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ)
    (hr : r ≠ 0) (hs : ∀ i, s i ≠ 0) (hP : total s g ≠ 0)
    (h : 8 ≤ (total s g).rootMultiplicity r) :
    (g 2).value r ≠ 0 := by
  intro hc
  have e : s 0*((g 0).value r)^3 + s 1*((g 1).value r)^3 +
      s 2*((g 2).value r)^3 = 0 := by
    have root : (total s g).eval r = 0 := (rootMultiplicity_pos hP).mp (by omega)
    simpa [total, Fin.sum_univ_three, Arm.poly, Arm.value, Arm.leftMass, Arm.rightMass] using root
  rw [hc] at e
  by_cases ha : (g 0).value r = 0
  · have hb : (g 1).value r = 0 := by simpa [ha, hs] using e
    have all : ∀ i, (g i).value r = 0 := by
      intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    have b := maxkieff_common s g r hr hP all
    omega
  · have hb : (g 1).value r ≠ 0 := by
      intro hh
      simp [hh,ha,hs] at e
    have b := order_le_seven_single s g r hr hs hP ha hb hc
    omega

/-- No hypothesis that the input values or weights are nonzero is needed. -/
theorem necessary_eight (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ)
    (hr : r ≠ 0) (hP : total s g ≠ 0) (h : 8 ≤ (total s g).rootMultiplicity r) :
    (∀ i, s i ≠ 0) ∧ (∀ i, (g i).value r ≠ 0) ∧
    Function.Injective (fun i => (g i).mean r) := by
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    let e := Equiv.swap (2 : Fin 3) i
    have a := last_active (s ∘ e) (g ∘ e) r hr
      (by rwa [total_perm]) (by rwa [total_perm])
    simpa [e] using a
  have hg : ∀ i, (g i).value r ≠ 0 := by
    intro i
    let e := Equiv.swap (2 : Fin 3) i
    have a := last_nonzero (s ∘ e) (g ∘ e) r hr (fun j => hs (e j))
      (by rwa [total_perm]) (by rwa [total_perm])
    simpa [e] using a
  refine ⟨hs,hg,?_⟩
  by_contra collision
  have low := EqualMean.order_le_six_of_mean_collision s g r hr hs hg hP collision
  omega

#print axioms necessary_eight
end BinomialOrder
