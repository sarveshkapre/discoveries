import First
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

def active (w : ℕ) (x : Bag) :=
  (strictCone w x).filter fun t => Krow w t x ≠ 0

def deep (w : ℕ) (x : Bag) := (active w x).filter fun t => ¬card t = card x

def special (w : ℕ) (x t : Bag) := Below w x ∧ isExchange w x t

def residual (w : ℕ) (x : Bag) := (deep w x).filter fun t => ¬special w x t

def Remaining : Prop :=
  ∀ (w : ℕ) (x : Bag), 1 < w → High 1 x → 0 < card x → (∀ a ∈ x, a ≤ w) →
    ∑ t ∈ residual w x, ticket w x t ≤ 5/8

lemma budget (h : Remaining) (hw : 1 < w) (hx : High 1 x)
    (hn : 0 < card x) (hm : ∀ a ∈ x, a ≤ w) :
    ∑ t ∈ strictCone w x, ticket w x t ≤ 1 := by
  have h1 : ∑ t ∈ (active w x).filter (fun t => card t = card x), ticket w x t ≤ 1/4 := by
    apply first_budget hw hx hm
    intro t ht
    obtain ⟨ht',e⟩ := Finset.mem_filter.mp ht
    exact ⟨e,(Finset.mem_filter.mp ht').2⟩
  have h2 : ∑ t ∈ (deep w x).filter (special w x), ticket w x t ≤ 1/8 := by
    by_cases lt : Below w x
    · exact all_exchanges hw hx lt _ (fun t ht => (Finset.mem_filter.mp ht).2.2)
    · have q : (deep w x).filter (special w x) = ∅ := by ext t;simp [special,lt]
      rw [q,Finset.sum_empty];norm_num
  have left := h w x hw hx hn hm
  have a1 := Finset.sum_filter_add_sum_filter_not (active w x) (fun t => card t = card x) (ticket w x)
  have a2 := Finset.sum_filter_add_sum_filter_not (deep w x) (special w x) (ticket w x)
  have eq : ∑ t ∈ active w x, ticket w x t = ∑ t ∈ strictCone w x, ticket w x t := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht nt
    have z : Krow w t x = 0 := by_contra fun q => nt (Finset.mem_filter.mpr ⟨ht,q⟩)
    simp [ticket,fare,z]
  unfold residual at left
  unfold deep at left h2 a2
  linarith

theorem induction_bound (cond : Remaining) (hx : High 1 x) (hn : 0 < card x) :
    |(value x : ℝ)| ≤ potential x := by
  induction x using (measure Multiset.card).wf.induction with
  | h s ih =>
    have ne : s.toFinset.Nonempty := by
      obtain ⟨w,m⟩ := card_pos_iff_exists_mem.mp hn
      exact ⟨w,mem_toFinset.mpr m⟩
    obtain ⟨w,m,h⟩ := Finset.exists_max_image s.toFinset id ne
    obtain ⟨x,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp m)
    have hm : ∀ a ∈ x, a ≤ w := fun a ha => h a (by simp [ha])
    have hs := hx
    obtain ⟨hw,hx⟩ := high_cons.mp hx
    by_cases n : 0 < card x
    · rw [Krow_rec hw hx n,Int.cast_neg,abs_neg,Int.cast_sum]
      have u := bulk_pos hs
      calc
        _ ≤ ∑ t ∈ strictCone w x, |((Krow w t x * value t : ℤ):ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ strictCone w x, ticket w x t * potential (w ::ₘ x) := by
          apply Finset.sum_le_sum
          intro t ht
          obtain ⟨ne',mt⟩ := Finset.mem_erase.mp ht
          have e := mem_cone.mp mt
          have l : card t < card (w ::ₘ x) := lt_of_not_ge (fun g => ne' (up_same e g).symm)
          rw [Int.cast_mul,abs_mul,←priced hw hx hm e]
          exact mul_le_mul_of_nonneg_left (ih t l (high_mono hs e) (nonzero_up hn e)) (abs_nonneg _)
        _ ≤ _ := by
          rw [←Finset.sum_mul]
          exact mul_le_of_le_one_left (by unfold potential; positivity) (budget cond hw hx n hm)
    · have z := card_eq_zero.mp (Nat.eq_zero_of_not_pos n)
      rw [z,singleton_value,Int.cast_one,abs_one]
      exact potential_single hw

theorem polynomial_if (h : Remaining) (hx : High 1 x) (hn : 0 < card x) :
    |value x| ≤ (x.prod:ℤ)^8 := by
  apply (Int.cast_le (R:=ℝ)).mp
  rw [Int.cast_abs,Int.cast_pow,Int.cast_natCast]
  exact (induction_bound h hx hn).trans (potential_upper hx hn)

theorem sorted_if (h : Remaining) (l : State) (hl : l.Pairwise (· ≤ ·))
    (ha : ∀ a ∈ l, 1<a) (hn : 0<l.length) : |mobiusTop l| ≤ (l.prod:ℤ)^8 := by
  have g := polynomial_if (x:=(l:Bag)) h (fun a m => ha a (mem_coe.mp m)) (by simpa using hn)
  simpa only [value,line_coe hl,prod_coe] using g

#print axioms budget
#print axioms sorted_if
end Tree

end
end FactorPoset.Filter
