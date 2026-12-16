import AtlasIncidence

/-! The incidence upper bound for any strict additive scorer. -/
namespace Assignment
open Equiv Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def Pivot (F : Atlas n → ℝ) (k : ℕ) (p : Atlas n) : Prop :=
  ∃ C : Column n k, Agrees p C ∧ ∀ q, Agrees q C → q ≠ p → F q < F p

theorem pivot_independent (K : Type) [Field K] (k : ℕ) (F : Atlas n → ℝ)
    (P : Atlas n → Prop) (h : ∀ p, P p → Pivot F k p) :
    LinearIndependent K (fun p : {p // P p} => row K k p.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  by_contra hp
  let S := univ.filter (fun i : {p // P p} => g i ≠ 0)
  obtain ⟨a,ha,hm⟩ := exists_min_image S (fun i => F i.val) ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨C,hc,hl⟩ := h a.val a.property
  have z := congrFun hg C
  rw [Finset.sum_apply C univ (fun i : {p // P p} => g i • row K k i.val),Pi.zero_apply] at z
  rw [sum_eq_single a] at z
  · exact (mem_filter.mp ha).2 (by simpa [row,hc] using z)
  · intro i _ hi
    by_cases he : g i = 0
    · simp [he]
    have hn : ¬ Agrees i.val C := fun he' =>
      not_le_of_gt (hl i.val he' (fun e => hi (Subtype.ext e))) (hm i (mem_filter.mpr ⟨mem_univ _,he⟩))
    simp [row,hn]
  · simp

theorem pivot_bound (k : ℕ) (F : Atlas n → ℝ) (P : Atlas n → Prop)
    (h : ∀ p, P p → Pivot F k p) :
    Fintype.card {p // P p} ≤ Fintype.card {p : Atlas n // Long p k} := by
  classical
  have hi := pivot_independent ℚ k F P h
  let v := fun p : {p : Atlas n // Long p k} => row ℚ k p.val
  rw [← finrank_span_eq_card hi]
  refine (Submodule.finrank_mono ?_).trans (finrank_range_le_card v)
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  exact span_long ℚ k p.val

abbrev Table (n : ℕ) := Fin n → Fin n → ℝ
def total (B : Table n) (p : Atlas n) : ℝ := ∑ i, B i (p i)
def Gets (B : Table n) (p : Atlas n) (k : ℕ) : Prop :=
  ∃ (a : Fin n → ℝ) (S : Finset (Fin n)), S.card = k ∧
    ∀ i ∈ S, ∀ j, j ≠ p i → B i j + a j < B i (p i) + a (p i)

theorem gets_pivot (B : Table n) (k : ℕ) (p : Atlas n) (h : Gets B p k) :
    Pivot (total B) k p := by
  obtain ⟨a,S,hS,win⟩ := h
  refine ⟨(⟨S,hS⟩,p),fun _ _ => rfl,?_⟩
  intro q he hne
  change ∀ i ∉ S, q i = p i at he
  have hle (i : Fin n) (hi : q i ≠ p i) : B i (q i) + a (q i) < B i (p i) + a (p i) :=
    win i (by_contra fun h' => hi (he i h')) _ hi
  have strict : (∑ i, (B i (q i) + a (q i))) < ∑ i, (B i (p i) + a (p i)) := by
    apply sum_lt_sum
    · intro i _
      by_cases hm : q i = p i
      · rw [hm]
      · exact (hle i hm).le
    · by_contra! H
      exact hne (Equiv.ext fun i => by
        by_contra hd
        exact not_le_of_gt (hle i hd) (H i (mem_univ i)))
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp q a,Equiv.sum_comp p a] at strict
  exact lt_of_add_lt_add_right strict

theorem upper_tail (B : Table n) (k : ℕ) :
    Fintype.card {p : Atlas n // Gets B p k} ≤ Fintype.card {p : Atlas n // Long p k} :=
  pivot_bound k (total B) _ (gets_pivot B k)

end
end Assignment
#print axioms Assignment.pivot_independent
#print axioms Assignment.pivot_bound
#print axioms Assignment.gets_pivot
#print axioms Assignment.upper_tail
