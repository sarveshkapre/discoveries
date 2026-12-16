import Mathlib

/-! A direct decreasing-layer decomposition and its order property. -/
namespace Assignment
open Equiv Finset
noncomputable section
variable {n : ℕ}
abbrev Atlas (n : ℕ) := Perm (Fin n)
def Long (p : Atlas n) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), k ≤ S.card ∧ StrictMonoOn p (S : Set (Fin n))

def Below (p : Atlas n) (i : Fin n) (S : Finset (Fin n)) : Prop :=
  StrictMonoOn p (S : Set (Fin n)) ∧ ∀ x ∈ S, x < i ∧ p x < p i

theorem extend_below {p : Atlas n} {i : Fin n} {S : Finset (Fin n)} (h : Below p i S) :
    StrictMonoOn p (↑(insert i S) : Set (Fin n)) ∧ (insert i S).card = S.card+1 := by
  have hi : i ∉ S := fun e => (lt_irrefl _ (h.2 i e).1)
  refine ⟨?_,card_insert_of_notMem hi⟩
  intro x hx y hy hxy
  simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hx hy
  rcases hx with rfl|hx
  · rcases hy with rfl|hy
    · exact False.elim (lt_irrefl _ hxy)
    · exact False.elim (not_lt_of_ge (h.2 y hy).1.le hxy)
  rcases hy with rfl|hy
  · exact (h.2 x hx).2
  exact h.1 hx hy hxy

theorem decreasing_layers (p : Atlas n) (k : ℕ) (h : ¬Long p k) :
    ∃ c : Fin n → ℕ, (∀ i, c i < k-1) ∧
      ∀ i j, i < j → c i = c j → p j < p i := by
  classical
  have find (i : Fin n) : ∃ S, Below p i S ∧ ∀ T, Below p i T → T.card ≤ S.card := by
    let U := univ.filter (Below p i)
    have hempty : (∅ : Finset (Fin n)) ∈ U := by simp [U,Below,StrictMonoOn]
    obtain ⟨S,hS,hm⟩ := exists_max_image U Finset.card ⟨_,hempty⟩
    exact ⟨S,(mem_filter.mp hS).2,fun T ht => hm T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
  choose S hS hm using find
  refine ⟨fun i => (S i).card,?_,?_⟩
  · intro i
    obtain ⟨hs,hc⟩ := extend_below (hS i)
    have hlt : (insert i (S i)).card < k := lt_of_not_ge fun e => h ⟨_,e,hs⟩
    dsimp
    omega
  · intro i j hij he
    by_contra hn
    have he' : p i < p j := lt_of_le_of_ne (not_lt.mp hn) (p.injective.ne hij.ne)
    obtain ⟨hs,hc⟩ := extend_below (hS i)
    have aux : Below p j (insert i (S i)) := by
      refine ⟨hs,?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨hij,he'⟩
      have hxi := (hS i).2 x hx
      exact ⟨hxi.1.trans hij,hxi.2.trans he'⟩
    have ht := hm j _ aux
    dsimp at he
    omega

def fiber (p : Atlas n) (c : Fin n → ℕ) : Finset (Atlas n) :=
  univ.filter fun q => ∀ i, c (p.symm (q i)) = c i

def orderKey (p : Atlas n) : Lex (Fin n → Fin n) := toLex (fun i => p i)

theorem first_decrease (p q : Atlas n) (c : Fin n → ℕ)
    (hc : ∀ i j, i < j → c i = c j → p j < p i)
    (h : q ∈ fiber p c) (hne : q ≠ p) : orderKey q < orderKey p := by
  let U := univ.filter (fun i => q i ≠ p i)
  have ne : U.Nonempty := by
    by_contra H
    apply hne
    apply Equiv.ext
    intro i
    by_contra hh
    exact H ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
  let i := U.min' ne
  have he : q i ≠ p i := (mem_filter.mp (min'_mem U ne)).2
  have before (j : Fin n) (hj : j < i) : q j = p j := by
    by_contra hd
    exact not_le_of_gt hj (min'_le U j (mem_filter.mpr ⟨mem_univ _,hd⟩))
  let j := p.symm (q i)
  have heq : p j = q i := p.apply_symm_apply _
  have hij : i < j := by
    rcases lt_trichotomy i j with h'|h'|h'
    · exact h'
    · exact False.elim (he (heq.symm.trans (congrArg p h'.symm)))
    · exact False.elim (h'.ne (q.injective ((before j h').trans heq)))
  have dec := hc i j hij ((mem_filter.mp h).2 i).symm
  rw [heq] at dec
  exact ⟨i,before,dec⟩

end
end Assignment
#print axioms Assignment.extend_below
#print axioms Assignment.decreasing_layers
#print axioms Assignment.first_decrease
