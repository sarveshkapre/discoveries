import Mathlib

/-!
For a finite alphabet of factors, the sum of reciprocal powers controls
the largest number of distinct permutations of one multiset of factors.
-/
namespace Permutations
open Finset Filter

theorem type_bound (s : Finset ℕ) (n : ℕ) : (s.sym n).card ≤ (n+1)^s.card := by
  let f : ↥(s.sym n) → (↥s → Fin (n+1)) := fun m a =>
    ⟨Multiset.count a.val (m.val : Multiset ℕ),
      Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans_eq Sym.card_coe)⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Sym.ext
    apply Multiset.ext.mpr
    intro i
    by_cases hmem : i ∈ s
    · exact congrArg Fin.val (congrFun h ⟨i,hmem⟩)
    have hx : i ∉ (x.val : Multiset ℕ) := fun hi => hmem (mem_sym_iff.mp x.property i hi)
    have hy : i ∉ (y.val : Multiset ℕ) := fun hi => hmem (mem_sym_iff.mp y.property i hi)
    rw [Multiset.count_eq_zero_of_notMem hx, Multiset.count_eq_zero_of_notMem hy]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hi

noncomputable def weight (α : ℝ) (a : ℕ) := (a : ℝ) ^ (-α)

theorem weight_prod (α : ℝ) (x : Multiset ℕ) :
    (x.map (weight α)).prod = ((x.prod : ℝ)^α)⁻¹ := by
  rw [← Real.rpow_neg (by positivity)]
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.prod_cons, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Multiset.map_cons, Multiset.prod_cons, ih]
    rfl

theorem ordered_upper (s : Finset ℕ) (α : ℝ) (hs : ∀ a ∈ s, 0 < a)
    (hle : ∑ a ∈ s, weight α a ≤ 1) {n : ℕ} (x : Sym ℕ n) (hx : x ∈ s.sym n) :
    ((x : Multiset ℕ).countPerms : ℝ) ≤ ((x : Multiset ℕ).prod : ℝ)^α := by
  have hp : 0 < (x : Multiset ℕ).prod :=
    Multiset.prod_pos fun i hi => hs i (mem_sym_iff.mp hx i hi)
  have hn : 0 ≤ ∑ a ∈ s, weight α a :=
    sum_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  have hm : (∑ a ∈ s, weight α a)^n ≤ 1 := pow_le_one₀ hn hle
  rw [Finset.sum_pow] at hm
  simp_rw [weight_prod] at hm
  have h := (single_le_sum (f := fun k : Sym ℕ n =>
      ((k : Multiset ℕ).countPerms : ℝ) * (((k : Multiset ℕ).prod : ℝ)^α)⁻¹)
      (fun _ _ => by positivity) hx).trans hm
  rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at h

theorem ordered_lower (s : Finset ℕ) (α C : ℝ) (hs : ∀ a ∈ s, 0 < a)
    (hc : 0 < C) (hgt : 1 < ∑ a ∈ s, weight α a) :
    ∀ᶠ n in atTop, ∃ x ∈ s.sym n,
      C * ((x : Multiset ℕ).prod : ℝ)^α < ((x : Multiset ℕ).countPerms : ℝ) := by
  let b := ∑ a ∈ s, weight α a
  have hb : 0 < b := lt_trans zero_lt_one hgt
  have hev := (tendsto_pow_const_div_const_pow_of_one_lt s.card hgt).eventually_lt_const
    (show (0:ℝ) < (2^s.card * C)⁻¹ by positivity)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn h1
  have hsize : ((s.sym n).card : ℝ) * C < b^n := by
    have ht : (n : ℝ)^s.card / b^n < (2^s.card * C)⁻¹ := hn
    rw [← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at ht
    have hle : ((s.sym n).card : ℝ) ≤ ((n:ℝ)*2)^s.card := by
      exact_mod_cast (type_bound s n).trans (Nat.pow_le_pow_left (by omega) _)
    apply (mul_le_mul_of_nonneg_right hle hc.le).trans_lt
    rwa [mul_pow, mul_assoc]
  unfold b at hsize
  rw [Finset.sum_pow] at hsize
  simp_rw [weight_prod] at hsize
  by_contra! h
  apply hsize.not_ge
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  have hp : 0 < (x : Multiset ℕ).prod :=
    Multiset.prod_pos fun i hi => hs i (mem_sym_iff.mp hx i hi)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact h x hx

#print axioms ordered_lower
#print axioms ordered_upper
end Permutations
