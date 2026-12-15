import Line
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


def gain (f g : Line) := ∫ x, (oneZero (f x) (g x) : ℝ) ∂unif

variable {f g : Line}

lemma gain_int (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => (oneZero (f x) (g x) : ℝ)) unif := by
  have hm : Measurable (fun x => (oneZero (f x) (g x) : ℝ)) :=
    (measurable_of_countable (fun p : Bool × Bool => (oneZero p.1 p.2 : ℝ))).comp (hf.prodMk hg)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with x
  cases f x <;> cases g x <;> norm_num [oneZero]

lemma gain_left (hf : Measurable f) (hg : Measurable g) : gain f g ≤ mass f := by
  apply integral_mono (gain_int hf hg) (vint hf)
  intro x
  change (oneZero (f x) (g x) : ℝ) ≤ v (f x)
  cases f x <;> cases g x <;> norm_num [v,oneZero]

lemma gain_right (hf : Measurable f) (hg : Measurable g) : gain f g ≤ 1 - mass g := by
  have h : gain f g ≤ ∫ x, 1 - v (g x) ∂unif := by
    apply integral_mono (gain_int hf hg) ((integrable_const 1).sub (vint hg))
    intro x
    change (oneZero (f x) (g x) : ℝ) ≤ 1 - v (g x)
    cases f x <;> cases g x <;> norm_num [v,oneZero]
  simpa [integral_sub (integrable_const 1) (vint hg),mass] using h

lemma gain_eq_left (h : ∀ x, f x = true → g x = false) : gain f g = mass f := by
  apply integral_congr_ae
  filter_upwards with x
  cases he : f x
  · simp [oneZero,v]
  · simp [oneZero,v,h x he]

lemma gain_eq_right (hg : Measurable g) (h : ∀ x, g x = false → f x = true) :
    gain f g = 1 - mass g := by
  have he : gain f g = ∫ x, 1 - v (g x) ∂unif := by
    apply integral_congr_ae
    filter_upwards with x
    cases hy : g x
    · simp [oneZero,v,h x hy]
    · simp [oneZero,v]
  simpa [integral_sub (integrable_const 1) (vint hg),mass] using he

lemma first (hf : Measurable f) (b : Bool) :
    gain f (fun _ => b) = gain (lo (mass f)) (fun _ => b) := by
  cases b
  · rw [gain_eq_left (by simp), gain_eq_left (by simp),lo_mass (mass_range hf)]
  · simp [gain,oneZero]

lemma last (a : Bool) (hg : Measurable g) :
    gain (fun _ => a) g = gain (fun _ => a) (lo (mass g)) := by
  cases a
  · simp [gain,oneZero]
  · rw [gain_eq_right hg (by simp), gain_eq_right (mlo _) (by simp),lo_mass (mass_range hg)]

lemma front_high (hf : Measurable f) (hg : Measurable g) :
    gain f g ≤ gain (hi (mass f)) (lo (mass g)) := by
  by_cases h : mass f + mass g ≤ 1
  · rw [gain_eq_left (f:=hi _) (g:=lo _) (by simp [hi,lo]; intro x hx; linarith),
      hi_mass (mass_range hf)]
    exact gain_left hf hg
  · rw [gain_eq_right (mlo _) (f:=hi _) (by simp [hi,lo]; intro x hx; linarith),
      lo_mass (mass_range hg)]
    exact gain_right hf hg

lemma front_low (hf : Measurable f) (hg : Measurable g) :
    gain f g ≤ gain (lo (mass f)) (hi (mass g)) := by
  by_cases h : mass f + mass g ≤ 1
  · rw [gain_eq_left (f:=lo _) (g:=hi _) (by simp [hi,lo]; intro x hx; linarith),
      lo_mass (mass_range hf)]
    exact gain_left hf hg
  · rw [gain_eq_right (mhi _) (f:=lo _) (by simp [hi,lo]; intro x hx; linarith),
      hi_mass (mass_range hg)]
    exact gain_right hf hg

end
end NestedCut.Four.Rect
