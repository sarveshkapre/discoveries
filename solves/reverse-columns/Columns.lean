import FourObstruction
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


/-- Charge a bag once, independently of the number of merge histories. -/
def load (s : Bag) := bulk s / 4^card s

def total (A : Finset Bag) := ∑ s ∈ A, load s

lemma lnonneg (s : Bag) : 0 ≤ load s := by
  apply div_nonneg _ (by positivity)
  apply Multiset.prod_nonneg
  intro a h
  obtain ⟨b,_,rfl⟩ := mem_map.mp h
  exact Tree.nonneg b

lemma lpos (h : High 1 s) : 0 < load s :=
  div_pos (bulk_pos h) (by positivity)

lemma ladd (s t : Bag) : load (s+t) = load s * load t := by
  rw [load,load,load,card_add,pow_add,div_mul_div_comm]
  simp [bulk]

lemma lone (n : ℕ) : load (n ::ₘ 0) = mass n / 4 := by
  simp [load,bulk]

lemma lcons (n : ℕ) (s : Bag) : load (n ::ₘ s) = mass n / 4 * load s := by
  simpa only [cons_add,zero_add,lone] using ladd (n ::ₘ 0) s

lemma total_nonneg (A : Finset Bag) : 0 ≤ total A :=
  Finset.sum_nonneg fun i _ => lnonneg i

lemma mono (h : A ⊆ B) : total A ≤ total B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _ => lnonneg a)

lemma union (A B : Finset Bag) : total (A ∪ B) ≤ total A + total B := by
  apply le_trans (le_add_of_nonneg_right (total_nonneg (A ∩ B)))
  exact le_of_eq Finset.sum_union_inter

lemma plus_one (t : Bag) (A : Finset Bag) : total (insert t A) ≤ load t + total A := by
  have h := union {t} A
  simpa [total] using h

lemma combination {ι : Type} (I : Finset ι) (U : ι → Finset Bag) :
    total (I.biUnion U) ≤ ∑ i ∈ I, total (U i) := by
  induction I using Finset.induction_on with
  | empty => simp [total]
  | @insert i I h ih =>
    rw [show (insert i I).biUnion U = U i ∪ I.biUnion U by ext;simp,Finset.sum_insert h]
    exact (union _ _).trans (add_le_add le_rfl ih)

lemma mapped {ι : Type} (I : Finset ι) (u : ι → Bag) :
    total (I.image u) ≤ ∑ i ∈ I, load (u i) := by
  induction I using Finset.induction_on with
  | empty => simp [total]
  | @insert i I h ih =>
    rw [Finset.image_insert,Finset.sum_insert h]
    exact (plus_one _ _).trans (add_le_add le_rfl ih)

def attach (A B : Finset Bag) := (A ×ˢ B).image fun p => p.1 + p.2

lemma combine (A B : Finset Bag) : total (attach A B) ≤ total A * total B := by
  unfold attach
  apply le_trans (mapped _ _)
  simp only [Finset.sum_product,ladd,←Finset.mul_sum,total,←Finset.sum_mul,le_refl]

lemma greater (hs : High 1 s) (ne : s ≠ 0) : 1 < s.prod := by
  obtain ⟨a,m⟩ := card_pos_iff_exists_mem.mp (card_pos.mpr ne)
  have e : 0 < s.prod := prod_pos fun i hi => Nat.zero_lt_of_lt (hs i hi)
  exact (hs a m).trans_le (Nat.le_of_dvd e (dvd_prod m))

#print axioms combine
end Reverse

end
end FactorPoset.Filter
