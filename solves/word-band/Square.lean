import Formula
import Threshold

namespace FactorPoset.Filter
open Multiset
open Permutations
variable {x : Bag} {w : ℕ}

lemma telescoping (n : ℕ) :
    ∑ i ∈ Finset.range n, weight 2 (i+2) ≤ 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    apply (add_le_add_left ih _).trans
    have h : 0 < (n:ℝ)+1 := by positivity
    have g : 0 < (n:ℝ)+2 := by positivity
    rw [weight,Real.rpow_neg (by positivity),Real.rpow_two]
    push_cast
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    field_simp
    nlinarith

theorem weight_sq (s : Finset ℕ) (h : ∀ a ∈ s, 1 < a) :
    ∑ a ∈ s, weight 2 a ≤ 1 := by
  let N := s.sup id
  have hs : s ⊆ (Finset.range N).image (fun i => i+2) := by
    intro a ha
    have b : a ≤ N := Finset.le_sup (f:=id) ha
    have c := h a ha
    exact Finset.mem_image.mpr ⟨a-2,Finset.mem_range.mpr (by omega),by omega⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=weight 2) hs
      (fun i _ _ => Real.rpow_nonneg (by positivity) _)).trans
  rw [Finset.sum_image (by intro a _ b _ g; dsimp at g; omega)]
  exact (telescoping N).trans (sub_le_self _ (by positivity))

theorem perms_sq (hx : High 1 x) : x.countPerms ≤ x.prod^2 := by
  have s : ∀ a ∈ x.toFinset, 1 < a := fun a h => hx _ (mem_toFinset.mp h)
  have t := ordered_upper x.toFinset 2 (fun i h => by have := s i h; omega)
    (weight_sq _ s) (n:=card x) (⟨x,rfl⟩ : Sym ℕ (card x))
    (Finset.mem_sym_iff.mpr fun i hi => mem_toFinset.mpr hi)
  rw [Real.rpow_two] at t
  change (x.countPerms:ℝ) ≤ (x.prod:ℝ)^2 at t
  exact_mod_cast t

theorem guarded_bound (hw : 1<w) (hx : High 1 x) (g : Good w x) :
    |mobiusTop (line (w ::ₘ x))| ≤ (x.prod:ℤ)^2 := by
  change |value (w ::ₘ x)| ≤ _
  rw [guarded_value hw hx g,abs_mul,abs_pow]
  simpa using (show (x.countPerms:ℤ) ≤ (x.prod:ℤ)^2 by exact_mod_cast perms_sq hx)

#print axioms perms_sq
#print axioms guarded_bound
end FactorPoset.Filter
