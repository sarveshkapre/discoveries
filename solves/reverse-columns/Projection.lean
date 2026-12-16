import Fan

namespace FactorPoset.Filter
open Multiset
variable {x y z r : Bag} {w a b : ℕ}

lemma Good.free (h : Good w x) : Free w x := h.elim free_of_prod PairCore.free

lemma window (hw : 1<w) (hx : High 1 x) (hn : 0 < card x) (g : Good w x) :
    ∃ D : Finset Bag, x ∈ D ∧ D ⊆ cone x ∧ (∀ z ∈ D, Good w z) ∧
      (∑ z ∈ D, score w z) = 0 := by
  rcases g with free | ⟨a,b,r,rfl,h⟩
  · have all (y) (e : y ∈ cone x) : High 1 y ∧ (¬ w ∣ y.prod) := by
      have u := mem_cone.mp e
      exact ⟨high_mono hx u,by rwa [←up_prod u]⟩
    refine ⟨cone x,mem_cone.mpr .refl,Finset.Subset.refl _,fun y e => Or.inl (all y e).2,?_⟩
    rw [score_sum hw (fun y e => ⟨(all y e).1,free_of_prod (all y e).2⟩),span_cone hx]
    exact cone_zero (by rw [card_cons]; omega)
  · let x := a ::ₘ b ::ₘ r
    let c := a*b ::ₘ r
    have u : up x c := (join a b r).reach
    have hc := high_mono hx u
    have core : ∀ y ∈ cone x \ cone c, PairCore w y := by
      intro y e
      simp only [Finset.mem_sdiff,mem_cone] at e
      exact guard_up h e.1 e.2
    refine ⟨cone x \ cone c,Finset.mem_sdiff.mpr ⟨mem_cone.mpr .refl,?_⟩,
      Finset.sdiff_subset,fun y e => Or.inr (core _ e),?_⟩
    · intro e
      have := up_card (mem_cone.mp e)
      simp [c] at this
    · have d := fun z (e : z ∈ cone x) => high_mono hx (mem_cone.mp e)
      have f := fun z (e : z ∈ cone c) => high_mono hc (mem_cone.mp e)
      have free := fun z hz => (core z hz).free
      rw [score_sum hw (fun y e => ⟨d _ (Finset.mem_sdiff.mp e).1,free y e⟩),
        span_diff hw d f free,span_cone hx,span_cone hc]
      exact difference_zero (stay u _) (by simp) (by simp [c])

lemma nonzero_up (h : 0 < card x) (e : up x y) : 0 < card y := by
  cases e with
  | refl => exact h
  | tail _ e => obtain ⟨_,_,_,_,rfl⟩ := e; simp

theorem cancel_score (hw : 1<w) (hx : High 1 x) (hn : 0 < card x) (g : Good w x) :
    score w x = 0 := by
  induction x using (measure Multiset.card).wf.induction with
  | h x ih =>
    obtain ⟨d,hd,sub,all,e⟩ := window hw hx hn g
    rw [Finset.sum_eq_single_of_mem x hd] at e
    · exact e
    · intro z hz ne
      have u := mem_cone.mp (sub hz)
      have lt : card z < card x := lt_of_not_ge (fun h => ne (up_same u h).symm)
      exact ih z lt (high_mono hx u) (nonzero_up hn u) (all z hz)

theorem consume (hw : 1<w) (hx : High 1 x) (hn : 0 < card x) (g : Good w x) :
    value (w ::ₘ x) = -∑ a ∈ x.toFinset, value (plug w x a) := by
  exact eq_neg_of_add_eq_zero_left ((score_eq hw hx g.free).symm.trans (cancel_score hw hx hn g))

#print axioms window
#print axioms consume
end FactorPoset.Filter
