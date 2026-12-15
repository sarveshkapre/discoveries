import Boxes
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


lemma lower_s : (0.4142 : ℝ) ≤ s := by
  unfold s
  nlinarith [sqrt_sq,Real.sqrt_nonneg 2]
lemma upper_s : s ≤ (0.4143 : ℝ) := by
  unfold s
  nlinarith [sqrt_sq]

abbrev small (f : Pt → ℝ) := (∫ z, f z ∂pairLaw) < 0.000001

namespace Cover
variable {p : Profile} {f : Pt → ℝ} (hf : Cover p f) (he : small f)

include hf he

lemma far : Up p.a p.b p.c 0.022 0.611 0.997 := by
  rcases p.cases3 0.022 0.611 0.997 (by norm_num [In]) (by norm_num [In])
    (by norm_num [In]) with h|h
  · exact h
  exfalso
  apply he.not_ge
  refine le_trans ?_ (hf.alone (a:=0.022) (b:=0.611) (c:=0.997) (d:=1) (r:=0.0239^2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
  · norm_num
  intro x y ha hb hc _
  refine ⟨⟨by dsimp; linarith, by dsimp; linarith, .inr (.inl hc)⟩,?_⟩
  have hx := h.2.1 x y hb.le hc.le
  have hy := mul_le_mul_of_nonneg_left (h.2.2 x y ha.le hc.le) s_pos.le
  have hh : p.val x y ≤ -0.0239 := by
    unfold Profile.val
    linarith only [hx,hy,lower_s,(p.ra x y).2]
  nlinarith only [hh]

lemma middle : Down p.a p.b p.c 0.022 0.426 0.684 := by
  rcases p.cases3 0.022 0.426 0.684 (by norm_num [In]) (by norm_num [In])
    (by norm_num [In]) with h|h
  case inr => exact h
  exfalso
  apply he.not_ge
  refine le_trans ?_ (hf.alone (a:=0.003) (b:=0.022) (c:=0.611) (d:=0.684) (r:=0.0275^2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_)
  · norm_num
  intro x y ha hb hc hd
  refine ⟨⟨ha,by dsimp; linarith,.inr (.inr (.inl ⟨hb,by dsimp; linarith⟩))⟩,?_⟩
  have hx := (hf.far he).1 x y hb.le hc.le
  have hy := mul_le_mul_of_nonneg_left (h.2.2 x y hb.le hd.le) s_pos.le
  have hh : 0.0275 ≤ p.val x y := by
    unfold Profile.val
    linarith only [hx,hy,lower_s,(p.rb x y).1]
  nlinarith only [hh]

omit hf in
lemma small_swap : small (fun z => f z.swap) := by
  unfold small
  rw [integral_prod_swap]
  exact he

lemma ceiling (x y : ℝ) (hx : x ≤ 0.426) (hy : 0.022 ≤ y) : p.b x y ≤ 0.684 :=
  (hf.swap.middle (small_swap he)).1 y x hy hx

end Cover

end
end NestedCut.Four.Rect
