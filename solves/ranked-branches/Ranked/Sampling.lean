import Ranked.Sample

/-!
# Check the routing law

At each step we can replace the last condition on the ray by its
split probability. All earlier conditions and the full environment
are measurable without the one uniform coordinate used at this step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked.Sample

theorem extend (a : Host) (n : ℕ) (v : Address) (j : ℕ) (Y : Space → ℝ)
    (m : Measurable[history rows rays a n] Y) (b : ∀ ω, Y ω ∈ Icc (0:ℝ) 1) :
    (∫ ω, if visits (rays a n ω) (v++[j]) then Y ω else 0 ∂law) =
    ∫ ω, if visits (rays a n ω) v then Y ω*clip (rows (a,v) ω j) else 0 ∂law := by
  let T : Space → Mark := fun ω =>
    (if visits (rays a n ω) v then Y ω else 0,rows (a,v) ω)
  have t : Measurable[dataAt (seen a n v.length)] T := by
    let _ : MeasurableSpace Space := dataAt (seen a n v.length)
    exact (Measurable.ite (prefix_meas a n v)
      (m.mono (history_le _ _ _) le_rfl) measurable_const).prodMk
        (visible_row (included _ _ _ _))
  have ind : IndepFun T (coin a n v.length) law :=
    data_independent t (visible_coin (mem_singleton _)) disjoint_compl_left
  have bound (ω) : (T ω).1 ∈ Icc (0:ℝ) 1 := by
    dsimp only [T]
    split
    · exact b _
    · exact ⟨le_rfl, zero_le_one⟩
  have h := fresh_choice (t.mono (data_le _) le_rfl) bound (row_valid (a,v))
      (uniform_law a n v.length) ind j
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change (if visits (draw (environment a ω) (points a n ω)) (v++[j]) then Y ω else 0) =
      if select (points a n ω v.length,environment a ω v) = j then
        (if visits (draw (environment a ω) (points a n ω)) v then Y ω else 0) else 0
    rw [if_congr (draw_next _ _ _ _) rfl rfl]
    by_cases e : select (points a n ω v.length,environment a ω v) = j <;> simp [e]
  · apply integral_congr_ae
    filter_upwards [row_valid (a,v)] with ω hw
    rw [clipped ⟨hw.1 j,hw.le_one j⟩]
    dsimp only [T]
    split <;> simp

theorem routing : Routing law rows rays := by
  refine ⟨ray_meas,?_⟩
  intro a n v
  induction v using List.reverseRecOn with
  | nil =>
    intro Y _ _
    simp [visits, prefixAt, weight, mass]
  | append_singleton v j ih =>
    intro Y m b
    let f : Space → ℝ := fun ω => Y ω * clip (rows (a,v) ω j)
    have fm : Measurable[history rows rays a n] f := by
      let _ := history rows rays a n
      have r : Measurable (rows (a,v)) :=
        (read (mem_univ (a,v))).mono le_sup_left le_rfl
      exact m.mul ((show Measurable clip by unfold clip; fun_prop).comp r.eval)
    have fb (ω) : f ω ∈ Icc (0:ℝ) 1 := weight_mem (b ω) (clip_mem _)
    refine (extend a n v j Y m b).trans ((ih f fm fb).trans ?_)
    apply integral_congr_ae
    filter_upwards [row_valid (a,v)] with ω hw
    simp only [f, clipped ⟨hw.1 j,hw.le_one j⟩, weight, mass_append,
      List.nil_append, mass, mul_one]
    ring

end Ranked.Sample
