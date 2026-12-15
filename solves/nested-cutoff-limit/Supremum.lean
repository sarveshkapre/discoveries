import Optimal

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

def scores : Set ℝ := {x | ∃ (n : ℕ) (f : Rule), Family n f ∧ 0 < n ∧
  x = (literal f n : ℝ)/(n:ℝ)^4}

lemma score_real (n : ℕ) (f : Rule) (hn : 0 < n) :
    (literal f n:ℝ)/(n:ℝ)^4 = 2*prob (liftRule f n) := by
  rw [lift_value _ hn,← directed_twice]
  push_cast
  ring

lemma limit_bound {v B : ℝ} (h : B ∈ upperBounds scores) (g : Fit 1 1 v) :
    v ≤ 3*B := by
  obtain ⟨q,f,hf,hq,hs⟩ := g
  have l := hs (fun s => q s) (by simpa only [Int.cast_natCast] using hq)
  have e := (hq.pow 4).const_mul (3*B)
  rw [one_pow,mul_one] at e
  apply le_of_tendsto_of_tendsto l e
  filter_upwards [eventually_gt_atTop (0:ℝ), hq.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with s hp hg
  have hn : 0 < q s := by
    by_contra! a
    simp [Nat.eq_zero_of_le_zero a] at hg
  have b := h (show (literal (f s) (q s):ℝ)/(q s:ℝ)^4 ∈ scores from ⟨_,_,hf s,hn,rfl⟩)
  rw [div_le_iff₀ (by positivity),count_formula] at b
  change (total (q s) (f s) (q s):ℝ) ≤ _ at b
  unfold value
  rw [div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [b]) (by positivity)

theorem exact_sup {r c u : ℝ} (o : Opt r c) (p : Top c u) : IsLUB scores (rate c u) := by
  constructor
  · rintro y ⟨n,f,g,hn,rfl⟩
    exact (div_le_iff₀ (by positivity)).mpr (ceiling o p g)
  intro B h
  linarith only [lower o p (fun _ g => limit_bound h g)]

theorem best :
    ∃ r c u : ℝ, Opt r c ∧ Top c u ∧ IsLUB scores (rate c u) ∧
      75884161491553714523/10^20 < rate c u ∧ rate c u < 75884161491553714524/10^20 ∧
      rate c u ≤ 2*lambda3 := by
  obtain ⟨r,c,u,o,p,l,h⟩ := choose
  refine ⟨r,c,u,o,p,exact_sup o p,l,h,(exact_sup o p).2 ?_⟩
  rintro _ ⟨n,f,_,hn,rfl⟩
  rw [score_real n f hn]
  exact mul_le_mul_of_nonneg_left (prob_le_lambda3 (lift_borel _ _)) (by norm_num)

lemma included (ps : List (ℕ × ℕ)) : Family (width ps) (assemble ps) := by
  induction ps with
  | nil => exact .nil _
  | cons p _ ih => exact .next p.1 p.2 (.rev ih)

theorem gap24 :
    26167/10^20 < sSup scores - 2*prob flipped24 ∧
    sSup scores - 2*prob flipped24 < 26169/10^20 := by
  obtain ⟨_,_,_,_,_,e,l,h,_⟩ := best
  have ex : scores.Nonempty := ⟨_,_,_,included widths24,by rw [width24]; decide,rfl⟩
  rw [e.csSup_eq ex,flipped_probability]
  constructor <;> linarith only [l,h]

#print axioms ceiling
#print axioms best
#print axioms gap24

end
end NestedCut.Unequal.Sharp
