import PermutationLayers

/-! Straighten rows of the partial-assignment matrix by cancelling paired
permutations. A column records all but k positions. Repeated columns are harmless. -/
namespace Assignment
open Equiv Finset
noncomputable section
variable {n : ℕ}

abbrev Column (n k : ℕ) := {S : Finset (Fin n) // S.card = k} × Atlas n

def Agrees {k : ℕ} (q : Atlas n) (C : Column n k) : Prop :=
  ∀ i, i ∉ C.1.val → q i = C.2 i

variable (K : Type) [Field K]

open scoped Classical in
def row (k : ℕ) (p : Atlas n) (C : Column n k) : K := if Agrees p C then 1 else 0
def signK (p : Atlas n) : K := ((Perm.sign p : ℤ) : K)

theorem signK_nonzero (p : Atlas n) : signK K p ≠ 0 := by
  have h : IsUnit ((Perm.sign p : ℤ) : K) := by
    simpa using (Perm.sign p).isUnit.map (Int.castRingHom K)
  exact h.ne_zero

theorem alternating_sum (k : ℕ) (hkpos : 0 < k) (p : Atlas n) (c : Fin n → ℕ) (hc : ∀ i, c i < k-1) :
    ∑ q ∈ fiber p c, signK K q • row K k q = 0 := by
  classical
  funext C
  rw [Finset.sum_apply C (fiber p c) (fun q => signK K q • row K k q),Pi.zero_apply]
  have hk : (range (k-1)).card < C.1.val.card := by
    rw [card_range,C.1.property]
    omega
  obtain ⟨i,hi,j,hj,hij,hcij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hk
    (f := c) (fun x _ => mem_range.mpr (hc x))
  have stay (x : Fin n) : c (swap i j x) = c x := by
    by_cases hxi : x=i
    · subst x; simp [hcij]
    by_cases hxj : x=j
    · subst x; simp [hcij]
    rw [swap_apply_of_ne_of_ne hxi hxj]
  have same (q : Atlas n) : row K k (q * swap i j) C = row K k q C := by
    have eq : Agrees (q * swap i j) C ↔ Agrees q C := by
      unfold Agrees
      apply forall_congr'
      intro x
      by_cases hx : x ∈ C.1.val
      · simp [hx]
      have hxi : x ≠ i := fun e => hx (e.symm ▸ hi)
      have hxj : x ≠ j := fun e => hx (e.symm ▸ hj)
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne hxi hxj]
    simp only [row,eq]
  apply sum_involution (fun q _ => q * swap i j)
  · intro q _
    have hs : signK K (q * swap i j) = -signK K q := by
      simp [signK,Perm.sign_mul,Perm.sign_swap hij]
    simp [Pi.smul_apply,same,hs]
  · intro q _ _ he
    have h := congrArg (fun r : Atlas n => r i) he
    simp [Perm.mul_apply] at h
    exact hij h.symm
  · intro q hq
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x
    exact ((mem_filter.mp hq).2 (swap i j x)).trans (stay x)
  · intro q _
    apply Equiv.ext
    intro x
    simp

theorem span_long (k : ℕ) (p₀ : Atlas n) :
    row K k p₀ ∈ Submodule.span K (Set.range (fun p : {p : Atlas n // Long p k} =>
      row K k p.val)) := by
  classical
  let W := Submodule.span K (Set.range (fun p : {p : Atlas n // Long p k} =>
    row K k p.val))
  let failed := univ.filter fun p : Atlas n => row K k p ∉ W
  by_contra h
  have hne : failed.Nonempty := ⟨p₀,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨p,hp,hm⟩ := exists_min_image failed orderKey hne
  have hfail : row K k p ∉ W := (mem_filter.mp hp).2
  have bad : ¬ Long p k := fun hL => hfail (Submodule.subset_span ⟨⟨p,hL⟩,rfl⟩)
  obtain ⟨c,hc,hd⟩ := decreasing_layers p k bad
  have hp' : p ∈ fiber p c := by simp [fiber]
  have hkpos : 0 < k := by
    by_contra! he
    exact bad ⟨∅,by simp [he],by simp [StrictMonoOn]⟩
  have hs := alternating_sum K k hkpos p c hc
  rw [← sum_erase_add _ _ hp'] at hs
  have mem : (∑ q ∈ (fiber p c).erase p, signK K q • row K k q) ∈ W := by
    apply W.sum_mem
    intro q hq
    apply W.smul_mem
    have hq' := mem_erase.mp hq
    by_contra hz
    exact not_le_of_gt (first_decrease p q c hd hq'.2 hq'.1)
      (hm q (mem_filter.mpr ⟨mem_univ _,hz⟩))
  apply hfail
  apply (W.smul_mem_iff (signK_nonzero K p)).mp
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hs)]
  exact W.neg_mem mem

end
end Assignment
#print axioms Assignment.signK_nonzero
#print axioms Assignment.alternating_sum
#print axioms Assignment.span_long
