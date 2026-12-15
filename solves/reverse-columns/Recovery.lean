import Charge
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Charge

def crossed (W : ℕ) (x t : Bag) : Prop :=
  ∃ (a : ℕ) (r : Bag), a ≤ W ∧
    x = crossInput (2^a) (2^(W-a)) r ∧ t = crossOut (2^W) (2^a) r ∧
    8*2^a < 2^W ∧ 8*2^a ∉ x

def weighted (w : ℕ) (x t : Bag) :=
  (volume t / volume (w ::ₘ x))^2 * |(Krow w t x : ℝ)|

theorem recovered {W : ℕ} (hw : 3 ≤ W) (hx : High 1 x) (lt : Below (2^W) x)
    (T : Finset Bag) (h : ∀ t ∈ T, crossed W x t) :
    ∑ t ∈ T, weighted (2^W) x t ≤ 1/2 := by
  unfold crossed at h
  choose! f res hf using h
  let g (a : ℕ) := (penny a + penny (W-a))/8
  have inj : Set.InjOn f (↑T) := by
    intro t ht u hu he
    obtain ⟨_,e,p,_⟩ := hf t ht
    obtain ⟨_,e',p',_⟩ := hf u hu
    rw [he] at e p
    have q := e.symm.trans e'
    simp [crossInput] at q
    exact p.trans (by rw [q];exact p'.symm)
  have ss : T.image f ⊆ Finset.range (W+1) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf t ht).1)
  calc
    _ ≤ ∑ t ∈ T, g (f t) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨le,e,p,sm,nx⟩ := hf t ht
      have eq := Nat.add_sub_of_le le
      have split : 2^W = 2^(f t) * 2^(W-f t) := by rw [←pow_add,eq]
      have big : 1 < 2^W := one_lt_pow₀ (by decide) (by omega)
      have coeff := cross_coeff big split hx lt sm nx e
      have b := term (f t) (W-f t) (by omega) (res t)
      rw [eq] at b
      conv_lhs => rw [weighted,p,coeff,e]
      simpa only [Int.cast_neg,Int.cast_one,abs_neg,abs_one,mul_one] using b
    _ = ∑ a ∈ T.image f, g a := (Finset.sum_image inj).symm
    _ ≤ ∑ a ∈ Finset.range (W+1), g a := by
      apply Finset.sum_le_sum_of_subset_of_nonneg ss
      intro a _ _;unfold g penny;positivity
    _ ≤ 1/2 := by
      have e := Finset.sum_range_reflect penny (W+1)
      rw [Nat.add_sub_cancel] at e
      unfold g
      rw [←Finset.sum_div,Finset.sum_add_distrib,e]
      linarith [pennies (W+1)]

open Powers in
theorem family (m : ℕ) :
    ∑ t ∈ (Finset.range m).image (child m), weighted (mark m) (base m) t ≤ 1/2 := by
  apply recovered (W:=4*m+4) (by omega) (high m) (small m)
  intro t ht
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
  have lt := Finset.mem_range.mp hk
  refine ⟨4*k+4,rest m k,by omega,?_,rfl,lt_pow lt,absent k m⟩
  rw [show 4*m+4-(4*k+4)=4*(m-k) by omega]
  exact selected lt

#print axioms recovered
#print axioms family
end Charge

end
end FactorPoset.Filter
