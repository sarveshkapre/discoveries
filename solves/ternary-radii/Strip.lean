import Corners
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {P : Plan} {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

variable {a : Targets}
set_option maxRecDepth 4096

def liftZero (R : J → Prop) (v : Point {j // R j}) : Point J :=
  fun j => if h : R j then v ⟨j,h⟩ else 0

lemma lift_stat (R : J → Prop) (v : Point {j // R j}) (s : Point J) :
    stat s (liftZero R v) = stat (restrictTo s R) v := by
  unfold stat
  rw [← Fintype.sum_subtype_add_sum_subtype R (fun j => ∑ c, s j c * liftZero R v j c)]
  have hz (j : {j // ¬R j}) : ∑ c, s j.val c * liftZero R v j.val c = 0 := by
    simp [liftZero,j.property]
  simp only [hz,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro j _
  simp [liftZero,restrictTo,j.property]

lemma strip_corner (R : J → Prop) (hc : Corner u q a) (f : Targets)
    (he : ∀ i c, massAt u q i c - center (a i c) =
      massAt (part u R) (restrictTo q R) i c - center (f i c)) :
    Corner (part u R) (restrictTo q R) f := by
  rintro ⟨v,hr,hm,hs,hb,⟨j,c,hpos⟩⟩
  apply hc
  refine ⟨liftZero R v,?_,?_,?_,?_,j.val,c,?_⟩
  · intro i b e
    by_cases h : R i
    · simpa [liftZero,h] using hr ⟨i,h⟩ b e
    · simp [liftZero,h]
  · intro i
    by_cases h : R i
    · simpa [liftZero,h] using hm ⟨i,h⟩
    · simp [liftZero,h]
  · intro z
    rw [lift_stat]
    exact hs z
  · intro z hz
    rw [lift_stat]
    apply hb z
    rw [active,mem_filter,show _ ∈ univ ↔ True from iff_true_intro (mem_univ z),true_and,show_err,← he]
    rw [active,mem_filter,show_err] at hz
    exact hz.2
  · simpa [liftZero,j.property] using hpos

lemma remaining_variance (R : J → Prop) (z : {j // ¬R j} → Color)
    (hz : restrictTo q (fun j => ¬R j) = test z) :
    stat (loss q) q = stat (loss (restrictTo q R)) (restrictTo q R) := by
  unfold stat
  rw [← Fintype.sum_subtype_add_sum_subtype R (fun j => ∑ c, loss q j c * q j c)]
  have e (j : {j // ¬R j}) (c : Color) : q j.val c = test z j c := by
    exact congrFun (congrFun hz j) c
  have g (j : {j // ¬R j}) : ∑ c, loss q j.val c * q j.val c = 0 := by
    apply sum_eq_zero
    intro c _
    simp only [loss,e,test]
    split <;> norm_num
  simp only [g,sum_const_zero,add_zero]
  rfl

lemma keep_budget (h : Refines q p) (hb : Budget p d) : Budget q d := by
  apply le_trans _ hb
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hj).2 (h _ _ he)⟩

theorem unique_at_corner (hc : Corner u p a) (hp : Valid p) (hq : Valid q)
    (hr : Refines q p) (he : ∀ z, stat (front u 18 z) q = stat (front u 18 z) p)
    (hw : ∀ z ∈ active (T u) (offset a) p, stat (T u z) q = stat (T u z) p) : q = p := by
  have h (j : J) (c : Color) : q j c ≤ p j c := by
    by_contra! ht
    apply hc
    refine ⟨q-p,?_,?_,?_,?_,j,c,sub_pos.mpr ht⟩
    · intro i b e
      simp [hr i b e,e]
    · intro i
      simp [sum_sub_distrib,hq.mass,hp.mass]
    · intro z
      rw [stat_sub,he,sub_self]
    · intro z hz
      rw [stat_sub,hw z hz,sub_self]
  funext j c
  by_contra hn
  have hlt := sum_lt_sum (s := univ) (fun z _ => h j z) ⟨c,mem_univ c,lt_of_le_of_ne (h j c) hn⟩
  rw [hp.mass,hq.mass] at hlt
  exact lt_irrefl _ hlt

#print axioms strip_corner
#print axioms remaining_variance
#print axioms unique_at_corner

end
end Ternary.Quad.Radii
