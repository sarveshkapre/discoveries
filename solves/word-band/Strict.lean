import Cube

namespace FactorPoset.Filter
open Multiset
open Permutations
variable {x : Bag} {w : ℕ}


open Finset in
theorem strict_upper (s : Finset ℕ) (α : ℝ) (hs : ∀ a ∈ s, 0 < a)
    (hle : ∑ a ∈ s, weight α a < 1) {n : ℕ} (hnz : 0<n) (x : Sym ℕ n) (hx : x ∈ s.sym n) :
    ((x : Multiset ℕ).countPerms : ℝ) < ((x : Multiset ℕ).prod : ℝ)^α := by
  have hp : 0 < (x : Multiset ℕ).prod :=
    Multiset.prod_pos fun i hi => hs i (mem_sym_iff.mp hx i hi)
  have hn : 0 ≤ ∑ a ∈ s, weight α a :=
    sum_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  have hm : (∑ a ∈ s, weight α a)^n < 1 := pow_lt_one₀ hn hle hnz.ne'
  rw [Finset.sum_pow] at hm
  simp_rw [weight_prod] at hm
  have h := (single_le_sum (f := fun k : Sym ℕ n =>
      ((k : Multiset ℕ).countPerms : ℝ) * (((k : Multiset ℕ).prod : ℝ)^α)⁻¹)
      (fun _ _ => by positivity) hx).trans_lt hm
  rwa [← div_eq_mul_inv, div_lt_iff₀ (by positivity), one_mul] at h

theorem strict_weight (s : Finset ℕ) (h : ∀ a ∈ s, 1 < a) :
    ∑ a ∈ s, weight 2 a < 1 := by
  let N := s.sup id
  have hs : s ⊆ (Finset.range N).image (fun i => i+2) := by
    intro a ha
    have b : a ≤ N := Finset.le_sup (f:=id) ha
    have c := h a ha
    exact Finset.mem_image.mpr ⟨a-2,Finset.mem_range.mpr (by omega),by omega⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=weight 2) hs
      (fun i _ _ => Real.rpow_nonneg (by positivity) _)).trans_lt
  rw [Finset.sum_image (by intro a _ b _ g; dsimp at g; omega)]
  exact (telescoping N).trans_lt (sub_lt_self _ (by positivity))

theorem strict_perms (hx : High 1 x) (hn : 0<card x) : x.countPerms < x.prod^2 := by
  have s : ∀ a ∈ x.toFinset, 1 < a := fun a h => hx _ (mem_toFinset.mp h)
  have t := strict_upper x.toFinset 2 (fun i h => by have := s i h; omega)
    (strict_weight _ s) (n:=card x) hn (⟨x,rfl⟩ : Sym ℕ (card x))
    (Finset.mem_sym_iff.mpr fun i hi => mem_toFinset.mpr hi)
  rw [Real.rpow_two] at t
  change (x.countPerms:ℝ) < (x.prod:ℝ)^2 at t
  exact_mod_cast t

#print axioms strict_perms
end FactorPoset.Filter
