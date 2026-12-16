import AdditiveCeiling

/-! A single table realizes the upper tail at every threshold. The slopes
are odd and each successive difference of the shared penalties is even. -/
namespace Assignment
open Equiv Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def ordered (n : ℕ) : Table n := fun i j => (2*(i.val:ℝ)+1)*j.val

def jump (p : Atlas n) (S : Finset (Fin n)) (t : ℕ) : ℕ :=
  (S.filter fun i => (p i).val ≤ t).sup (fun i => i.val+1)

def bias (p : Atlas n) (S : Finset (Fin n)) (j : Fin n) : ℝ :=
  -(∑ t ∈ range j.val, 2*(jump p S t:ℝ))

theorem across (p : Atlas n) (S : Finset (Fin n)) (i a b : Fin n) (h : a < b) :
    (ordered n i b + bias p S b) - (ordered n i a + bias p S a) =
      ∑ t ∈ Ico a.val b.val, ((2*(i.val:ℝ)+1) - 2*(jump p S t:ℝ)) := by
  let g : ℕ → ℝ := fun t => 2*(jump p S t:ℝ)
  have aux := sum_range_add_sum_Ico g (show a.val ≤ b.val from h.le)
  have aux' := sum_range_add_sum_Ico (fun _ => 2*(i.val:ℝ)+1) (show a.val ≤ b.val from h.le)
  simp only [sum_const,card_range,nsmul_eq_mul] at aux'
  unfold g at aux
  unfold ordered bias
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [aux,aux']

theorem price_subsequence (p : Atlas n) (S : Finset (Fin n))
    (mono : StrictMonoOn p (S : Set (Fin n))) (i : Fin n) (hi : i ∈ S)
    (j : Fin n) (hj : j ≠ p i) :
    ordered n i j + bias p S j < ordered n i (p i) + bias p S (p i) := by
  rcases lt_or_gt_of_ne hj with h|h
  · rw [← sub_pos,across p S i j (p i) h]
    apply sum_pos _ ⟨j.val,mem_Ico.mpr ⟨le_rfl,h⟩⟩
    intro t ht
    have up : jump p S t ≤ i.val := by
      apply Finset.sup_le
      intro u hu
      obtain ⟨hu',ht'⟩ := mem_filter.mp hu
      have he : p u < p i := Fin.lt_def.mpr (lt_of_le_of_lt ht' (mem_Ico.mp ht).2)
      have hul : u < i := lt_of_not_ge fun hge => not_le.mpr he (mono.monotoneOn hi hu' hge)
      exact hul
    have hh : (jump p S t : ℝ) ≤ i.val := by exact_mod_cast up
    linarith only [hh]
  · rw [← sub_neg,across p S i (p i) j h]
    apply sum_neg _ ⟨(p i).val,mem_Ico.mpr ⟨le_rfl,h⟩⟩
    intro t ht
    have low : i.val+1 ≤ jump p S t :=
      le_sup (f := fun x : Fin n => x.val+1) (mem_filter.mpr ⟨hi,(mem_Ico.mp ht).1⟩)
    have hh : (i.val:ℝ)+1 ≤ jump p S t := by exact_mod_cast low
    linarith only [hh]

theorem ordered_iff (p : Atlas n) (k : ℕ) :
    Gets (ordered n) p k ↔ Long p k := by
  constructor
  · rintro ⟨a,S,hs,win⟩
    refine ⟨S,hs.ge,?_⟩
    intro i hi j hj hij
    by_contra hn
    have hji : p j < p i := lt_of_le_of_ne (not_lt.mp hn) (p.injective.ne hij.ne.symm)
    have u := win i hi _ hji.ne
    have v := win j hj _ hji.ne.symm
    have x : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
    have y : ((p j).val:ℝ) < (p i).val := by exact_mod_cast (show (p j).val < (p i).val from hji)
    unfold ordered at u v
    linarith only [u,v,mul_pos (sub_pos.mpr x) (sub_pos.mpr y)]
  · rintro ⟨T,ht,hm⟩
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq ht
    exact ⟨bias p S,S,hc,price_subsequence p S (hm.mono hs)⟩

theorem sharp (B : Table n) (k : ℕ) :
    Fintype.card {p : Atlas n // Gets B p k} ≤
      Fintype.card {p : Atlas n // Gets (ordered n) p k} := by
  simpa only [ordered_iff] using upper_tail B k

theorem exact_rank (K : Type) [Field K] (n k : ℕ) :
    Module.finrank K (Submodule.span K (Set.range (row K k (n := n)))) =
      Fintype.card {p : Atlas n // Long p k} := by
  have hi := pivot_independent K k (total (ordered n)) (fun p => Long p k)
    (fun p h => gets_pivot _ _ _ ((ordered_iff p k).mpr h))
  rw [← finrank_span_eq_card hi]
  apply congrArg (fun U : Submodule K (Column n k → K) => Module.finrank K U)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact span_long K k p
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact Submodule.subset_span ⟨p.val,rfl⟩

end
end Assignment
#print axioms Assignment.price_subsequence
#print axioms Assignment.ordered_iff
#print axioms Assignment.sharp
#print axioms Assignment.exact_rank
