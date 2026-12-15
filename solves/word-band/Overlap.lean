import Fan
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

/-- Isolate the input entries forming one specified output. -/
theorem isolate (h : up x (a ::ₘ r)) :
    ∃ u v : Bag, x = u+v ∧ up u (a ::ₘ 0) ∧ up v r := by
  induction x using Multiset.induction_on generalizing a r with
  | empty =>
    have := up_card h
    simp at this
  | cons c x ih =>
    rcases peel h with ⟨y,hy,g⟩|⟨b,y,hy,g⟩
    · rcases cons_eq_cons.mp g with ⟨rfl,rfl⟩|⟨_,t,rfl,rfl⟩
      · exact ⟨_,_,by rw [cons_add,zero_add],.refl,hy⟩
      obtain ⟨u,v,rfl,hu,hv⟩ := ih hy
      exact ⟨u,c ::ₘ v,by rw [add_cons],hu,stay hv c⟩
    · rcases cons_eq_cons.mp g with ⟨rfl,rfl⟩|⟨_,t,rfl,rfl⟩
      · obtain ⟨u,v,rfl,hu,hv⟩ := ih hy
        exact ⟨c ::ₘ u,v,by rw [cons_add],(stay hu c).tail (join _ _ _),hv⟩
      rw [cons_swap b] at hy
      obtain ⟨u,v,rfl,hu,hv⟩ := ih hy
      exact ⟨u,c ::ₘ v,by rw [add_cons],hu,(stay hv c).tail (join _ _ _)⟩

/-- Coprimality forces the entire selected submultiset into the first output. -/
lemma strip (hu : High 1 u) (hw : 1 < w) (cop : u.prod.Coprime r.prod)
    (h : up (u+v) (w*u.prod ::ₘ r)) : up v (w ::ₘ r) := by
  induction u using Multiset.induction_on with
  | empty => simpa using h
  | cons c u ih =>
    rw [cons_add,prod_cons,mul_left_comm w] at h
    rw [high_cons] at hu
    rw [prod_cons,Nat.coprime_mul_iff_left] at cop
    have fail : c ∉ r := fun hc => (ne_of_gt hu.1) (cop.1.eq_one_of_dvd (dvd_prod hc))
    apply ih hu.2 cop.2
    rcases peel h with ⟨y,_,g⟩|⟨b,y,hy,g⟩
    · rcases cons_eq_cons.mp g with ⟨e,_⟩|⟨_,t,rfl,_⟩
      · have pos : 0 < u.prod := prod_pos fun i hi => (by have := hu.2 i hi;omega)
        have big := grow hu.1 (hw.trans_le (Nat.le_mul_of_pos_right w pos))
        omega
      · exact (fail (by simp)).elim
    rcases cons_eq_cons.mp g with ⟨e,rfl⟩|⟨_,t,rfl,_⟩
    · rw [Nat.eq_of_mul_eq_mul_left (show 0 < c by omega) e]
      exact hy
    · have := hu.1; have := cop.1.eq_one_of_dvd ((dvd_mul_right c b).trans (dvd_prod (mem_cons_self _ _))); omega

/-- Two different placements have a principal intersection of lower sets. -/
theorem overlap (hw : 1 < w) (hx : High 1 x)
    (hcop : a.Coprime (b*r.prod)) :
    up x (a ::ₘ w*b ::ₘ r) ∧ up x (b ::ₘ w*a ::ₘ r) ↔ up x (w ::ₘ a ::ₘ b ::ₘ r) := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨u,v,rfl,hu,_⟩ := isolate h
    have e := up_prod hu
    simp at e
    rw [cons_swap b,← e] at g
    rw [← e,← prod_cons] at hcop
    have res := strip (high_add.mp hx).1 hw hcop g
    have joinBoth := both hu res
    simpa only [cons_add,zero_add,cons_swap a w] using joinBoth
  intro g
  constructor
  · rw [cons_swap w a] at g
    exact g.tail ((join w b r).keep a)
  · exact g.tail (by rw [cons_swap b (w*a)]; exact join w a _)
end
end FactorPoset.Filter
#print axioms FactorPoset.Filter.overlap
