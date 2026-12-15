import OverlapTerm
import DoubleRule

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

/-- Invert the reachability indicators and charge the discrepancies to their outputs. -/
theorem signed_rows {D : Finset Bag} {c : Bag → ℤ} (hx : High 1 x) (hn : 0 < card x)
    (sub : cone (w ::ₘ x) ⊆ D)
    (rows : ∀ t ∈ D, ∃ f : Bag → ℤ, (∀ z, up x z →
      ∑ y ∈ cone z, f y = if up (w ::ₘ z) t then 1 else 0) ∧
      f x = (if t ∈ fan w x then 1 else 0) - c t) :
    score w x = ∑ t ∈ D, c t * value t := by
  choose! g hg using rows
  let f (y : Bag) := ∑ t ∈ D, g t y * value t
  have hf : f x = 0 := by
    apply zeta_zero
    intro z hz
    unfold f
    rw [Finset.sum_comm]
    have e : ∑ t ∈ D, (if up (w ::ₘ z) t then (1:ℤ) else 0) * value t = 0 := by
      refine Eq.trans ?_ (marked_sum w hn hz)
      symm
      apply Finset.sum_subset sub
      intro t _ ht
      have no : ¬up (w ::ₘ z) t :=
        fun hu => ht (mem_cone.mpr ((stay hz w).trans hu))
      rw [if_neg no,zero_mul]
    refine (Finset.sum_congr rfl ?_).trans e
    intro t ht
    rw [←Finset.sum_mul,(hg t ht).1 z hz]
  have e : D.filter (fun t => t ∈ fan w x) = fan w x := by
    ext t
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp fun ht => sub (mem_cone.mpr ((through hx _ _).mpr ⟨_,.refl,ht⟩))
  apply sub_eq_zero.mp
  apply Eq.trans _ hf
  unfold f score
  symm
  calc
    _ = ∑ t ∈ D, ((if t ∈ fan w x then value t else 0) - c t * value t) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [(hg t ht).2,sub_mul]
      simp
    _ = _ := by rw [Finset.sum_sub_distrib,←Finset.sum_filter,e]

theorem cube_rows {g : Bag → ℤ} (hw : 1<w) (hx : High 1 x) (hn : 0<card x) (h : w ∉ x)
    (he : x.prod = w*p^3) (hp : p.Prime) (hg : Resolves p 1 x g) :
    value (w ::ₘ x) + (∑ a ∈ x.toFinset, value (plug w x a)) =
      -(point (repeatedPair p w) x + g x) := by
  let D := insert (pivot p w) (cone (w ::ₘ x))
  let c (t : Bag) := point (pivot p w) t * (point (repeatedPair p w) x + g x)
  rw [←score_distinct hw hx h]
  have sub : cone (w ::ₘ x) ⊆ D := Finset.subset_insert ..
  have e : ∑ t ∈ D, c t * value t = -(point (repeatedPair p w) x + g x) := by
    rw [Finset.sum_eq_single_of_mem (pivot p w) (Finset.mem_insert_self ..)]
    · have v : value (pivot p w) = -1 := pair_value _ _
      rw [v];simp [c,point]
    · intro t _ ne; simp [c,point,ne]
  refine (signed_rows (c:=c) hx hn sub ?_).trans e
  intro t ht
  by_cases ne : t = pivot p w
  · subst t
    have ct : c (pivot p w) = point (repeatedPair p w) x + g x := by simp [c,point]
    rw [ct]
    exact corrected hw hx he hp hg
  have hu := mem_cone.mp ((Finset.mem_insert.mp ht).resolve_left ne)
  obtain ⟨f,hh,ev⟩ := ordinary hw hx h hp he ne hu
  exact ⟨f,hh,by rw [ev];simp [c,point,ne]⟩

#print axioms signed_rows
#print axioms cube_rows
end
end FactorPoset.Filter
