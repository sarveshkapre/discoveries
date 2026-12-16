import Outside
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


abbrev side (b : ℝ) := box b 0.426 0.022 0.038
abbrev leg (a : ℝ) := box 0.022 0.038 a 0.426
abbrev core := box 0.038 0.064 0.038 0.064
def clamp (b : ℝ) := max 0.064 (min 0.426 b)
def Profile.left (p : Profile) := clamp (p.b 0.038 0.064)
def Profile.right (p : Profile) := p.swap.left
lemma clamp_range (x : ℝ) : 0.064 ≤ clamp x ∧ clamp x ≤ 0.426 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

lemma mirror_box (f : Pt → ℝ) (a : ℝ) :
    (∫ z in side a, f z.swap ∂pairLaw) = ∫ z in leg a, f z ∂pairLaw := by
  rw [← integral_indicator (boxM _ _ _ _),← integral_indicator (boxM _ _ _ _),
    ← integral_prod_swap ((leg a).indicator f)]
  apply integral_congr_ae
  filter_upwards with z
  have he : z ∈ side a ↔ z.swap ∈ leg a := by
    simp [leg,side,box,and_comm]
  by_cases h : z ∈ side a
  · exact (indicator_of_mem h _).trans (indicator_of_mem (he.mp h) _).symm
  · exact (indicator_of_notMem h _).trans (indicator_of_notMem (mt he.mpr h) _).symm

namespace Cover
variable {p : Profile} {f : Pt → ℝ} (hf : Cover p f) (he : small f)
include hf he

lemma strip :
    (0.426-p.left)*0.00003211 ≤ ∫ z in side p.left, f z ∂pairLaw := by
  have hlo : 0.064 ≤ p.left := (clamp_range _).1
  have hhi : p.left ≤ 0.426 := (clamp_range _).2
  refine le_trans ?_ (hf.on_box (a:=p.left) (b:=0.426) (c:=0.022) (d:=0.038) (r:=0.04485^2)
    (by linarith) (by norm_num) hhi (by norm_num) (by norm_num) (by norm_num) ?_)
  · linarith
  intro x y ha hb hc hd
  refine ⟨⟨by dsimp; linarith,by dsimp; linarith,
    .inr (.inr (.inr (.inr ⟨by dsimp; linarith,by dsimp; linarith⟩)))⟩,?_⟩
  have hx : p.b 0.038 0.064 < x := by
    have hm : min 0.426 (p.b 0.038 0.064) < x := lt_of_le_of_lt (le_max_right _ _) ha
    exact (min_lt_iff.mp hm).resolve_left hb.asymm
  have h1 : p.a x y ≤ 0.064 := by
    rcases p.cases3 x 0.038 0.064 ⟨by linarith,by linarith⟩
      (by norm_num [In]) (by norm_num [In]) with h|h
    · exact False.elim (hx.not_ge (h.2.1 _ _ le_rfl le_rfl))
    · exact h.1 x y le_rfl hd.le
  have h2 := hf.ceiling he x y hb.le hc.le
  have h3 := mul_le_mul_of_nonneg_left (p.rc x y).2 s_pos.le
  have hh : p.val x y ≤ -0.04485 := by
    unfold Profile.val
    linarith only [h1,h2,h3,upper_s]
  nlinarith only [hh]

lemma left_le : p.left ≤ p.b 0.038 0.064 := by
  by_cases h : 0.064 ≤ p.b 0.038 0.064
  · exact max_le h (min_le_right _ _)
  have hq : p.left = 0.064 := max_eq_left (by
    exact le_trans (min_le_right _ _) (le_of_not_ge h))
  have he' := (hf.strip he).trans (hf.subset_cost _)
  rw [hq] at he'
  unfold small at he
  linarith

lemma leg_bound : (0.426-p.right)*0.00003211 ≤ ∫ z in leg p.right, f z ∂pairLaw :=
  (hf.swap.strip (small_swap he)).trans_eq (mirror_box f _)

lemma right_le : p.right ≤ p.a 0.064 0.038 :=
  hf.swap.left_le (small_swap he)

end Cover

end
end NestedCut.Four.Rect
