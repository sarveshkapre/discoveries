import TwoCost
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

/-- Terms of loss at least three, excluding the exchanges already charged. -/
def tailTerms (w : ℕ) (x : Bag) :=
  (residual w x).filter fun t => ¬ (card t + 1 = card x)

lemma structure_of_tail (hw : 1 < w) (hx : High 1 x) (m : t ∈ tailTerms w x) :
    card t + 3 ≤ card (w ::ₘ x) ∧ w ∉ t ∧ ¬special w x t ∧
      ∃ (a b : ℕ) (r : Bag), 1 < a ∧ a < b ∧ t = w*a ::ₘ w*b ::ₘ r ∧
        up x (w*b ::ₘ a ::ₘ r) ∧ up x (w*a ::ₘ b ::ₘ r) := by
  obtain ⟨mr,n2⟩ := Finset.mem_filter.mp m
  obtain ⟨md,ns⟩ := Finset.mem_filter.mp mr
  obtain ⟨ma,n1⟩ := Finset.mem_filter.mp md
  obtain ⟨ms,nz⟩ := Finset.mem_filter.mp ma
  have ne := (Finset.mem_erase.mp ms).1
  have l : card t < card (w ::ₘ x) := lt_of_not_ge (fun g => ne (up_same (Krow_reach nz) g).symm)
  rw [card_cons] at l ⊢
  exact ⟨by omega,miss_mark hw hx ne nz,ns,competing hw hx nz (by omega)⟩

def TailBound : Prop :=
  ∀ (w : ℕ) (x : Bag), 1 < w → High 1 x → 0 < card x → (∀ a ∈ x, a ≤ w) →
    ∑ t ∈ tailTerms w x, ticket w x t ≤ 3/8

theorem sufficient (cond : TailBound) : Remaining := by
  intro w x hw hx hn hm
  have b : ∑ t ∈ (residual w x).filter (fun t => card t + 1 = card x),
      ticket w x t ≤ 1/4 := by
    apply second_budget hw hx hm
    intro t ht
    obtain ⟨hr,e⟩ := Finset.mem_filter.mp ht
    have hd := (Finset.mem_filter.mp hr).1
    have ha := (Finset.mem_filter.mp hd).1
    exact ⟨e,(Finset.mem_filter.mp ha).2⟩
  have c := cond w x hw hx hn hm
  unfold tailTerms at c
  rw [←Finset.sum_filter_add_sum_filter_not (residual w x)
    (fun t => card t + 1 = card x) (ticket w x)]
  linarith

theorem conditional_bound (cond : TailBound) (l : State) (hl : l.Pairwise (· ≤ ·))
    (ha : ∀ a ∈ l, 1<a) (hn : 0<l.length) : |mobiusTop l| ≤ (l.prod:ℤ)^8 :=
  sorted_if (sufficient cond) l hl ha hn

#print axioms structure_of_tail
#print axioms conditional_bound
end Tree

end
end FactorPoset.Filter
