import Fiber

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

lemma zeta_zero (f : Bag → ℤ) (h : ∀ z, up x z → ∑ y ∈ cone z, f y = 0) :
    f x = 0 := by
  induction x using (measure Multiset.card).wf.induction with
  | h x ih =>
    have eq := h x .refl
    rw [Finset.sum_eq_single_of_mem x (mem_cone.mpr .refl)] at eq
    · exact eq
    · intro z hz ne
      have u := mem_cone.mp hz
      have lt : card z < card x := lt_of_not_ge (fun h => ne (up_same u h).symm)
      exact ih z lt (fun v hv => h v (u.trans hv))

lemma marked_sum (w : ℕ) (hn : 0 < card x) (hz : up x z) :
    ∑ t ∈ cone (w ::ₘ x), (if up (w ::ₘ z) t then (1:ℤ) else 0) * value t = 0 := by
  have sub : cone (w ::ₘ z) ⊆ cone (w ::ₘ x) :=
    fun t ht => mem_cone.mpr ((stay hz w).trans (mem_cone.mp ht))
  have g := nonzero_up hn hz
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  have e : (cone (w ::ₘ x)).filter (fun t => up (w ::ₘ z) t) = cone (w ::ₘ z) := by
    ext t
    rw [Finset.mem_filter,←mem_cone]
    exact and_iff_right_of_imp (fun h => sub h)
  rw [e]
  exact cone_zero (by rw [card_cons];omega)

theorem from_rows (hw : 1 < w) (hx : High 1 x) (h : w ∉ x) (hn : 0 < card x)
    (rows : ∀ t, up (w ::ₘ x) t → ∃ g, Represents w x t g) :
    value (w ::ₘ x) = -∑ a ∈ x.toFinset, value (plug w x a) := by
  have rep : ∀ t : Bag, ∃ g, t ∈ cone (w ::ₘ x) → Represents w x t g := by
    intro t
    by_cases hu : t ∈ cone (w ::ₘ x)
    · obtain ⟨g,hg⟩ := rows t (mem_cone.mp hu)
      exact ⟨g,fun _ => hg⟩
    exact ⟨fun _ => 0,fun hm => (hu hm).elim⟩
  choose g hg using rep
  let f (y : Bag) := ∑ t ∈ cone (w ::ₘ x), g t y * value t
  have hf : f x = 0 := by
    apply zeta_zero
    intro z hz
    unfold f
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl ?_).trans (marked_sum w hn hz)
    intro t ht
    rw [←Finset.sum_mul,(hg t ht).1 z hz]
  have s : score w x = 0 := by
    apply Eq.trans _ hf
    unfold f
    have e : (cone (w ::ₘ x)).filter (fun t => t ∈ fan w x) = fan w x := by
      ext t
      rw [Finset.mem_filter]
      exact and_iff_right_of_imp fun ht => mem_cone.mpr ((through hx _ _).mpr ⟨_,.refl,ht⟩)
    symm
    calc
      _ = ∑ t ∈ cone (w ::ₘ x), if t ∈ fan w x then value t else 0 := by
        refine Finset.sum_congr rfl (fun t ht => ?_)
        rw [(hg t ht).2]
        simp
      _ = _ := by rw [←Finset.sum_filter,e]; rfl
  exact eq_neg_of_add_eq_zero_left ((score_distinct hw hx h).symm.trans s)

theorem rule (hw : 1 < w) (hx : High 1 x) (h : w ∉ x) (hn : 0 < card x)
    (he : x.prod = w*d) (hd : Squarefree d) (hc : Covered w d) :
    value (w ::ₘ x) = -∑ a ∈ x.toFinset, value (plug w x a) := by
  exact from_rows hw hx h hn (fun _ => fiber hw hx h he hd hc)

#print axioms rule
end
end FactorPoset.Filter
