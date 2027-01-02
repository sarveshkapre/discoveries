import Sharing.Model.FiniteEntropy

/-! # Sampling one more variable from a finite conditional law

`withDraw p f K` keeps an outcome x of p and draws one new coordinate using
only f x. The entropy identity `draw_cost` is valid even at atoms of mass
zero. This is useful when the conditioning variable is a coalition's view.
-/

namespace CsirmazAudit.FiniteLaw
open Finset Real
noncomputable section

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- A second draw, independent of the old outcome given its reported value. -/
def withDraw (p : FiniteLaw Ω) (f : Ω → A) (K : A → FiniteLaw B) :
    FiniteLaw (Ω × B) where
  prob w := p.prob w.1 * (K (f w.1)).prob w.2
  nonneg w := mul_nonneg (p.nonneg _) ((K _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, total, mul_one]

variable (p : FiniteLaw Ω) (f : Ω → A) (K : A → FiniteLaw B)

omit [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype C] in
theorem draw_old (g : Ω → C) :
    margin (fun w ↦ g w.1) (p.withDraw f K).prob = margin g p.prob := by
  funext c
  unfold margin
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : g x = c
  · simp only [hx, if_true, withDraw, ← Finset.mul_sum, total, mul_one]
  · simp [hx]

omit [Fintype A] [DecidableEq A] [Fintype C] in
theorem draw_atom (g : Ω → C) (u : C → A) (hu : ∀ x, u (g x) = f x) (c : C) (b : B) :
    margin (fun w ↦ (w.2, g w.1)) (p.withDraw f K).prob (b, c) =
      margin g p.prob c * (K (u c)).prob b := by
  unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : g x = c
  · rw [← hx, hu]
    simp [withDraw]
  · simp [hx]

omit [Fintype A] [DecidableEq A] in
/-- Observing anything finer than f costs the same extra entropy for the new
coordinate. The new coordinate comes first in the pair. -/
theorem draw_cost (g : Ω → C) (u : C → A) (hu : ∀ x, u (g x) = f x) :
    entropy (margin (fun w ↦ (w.2, g w.1)) (p.withDraw f K).prob) =
      entropy (margin g p.prob) + ∑ x, p.prob x * entropy (K (f x)).prob := by
  unfold entropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [draw_atom p f K g u hu, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul]
  congr 1
  unfold margin
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_eq_single (g x)]
  · simp [hu]
  · intro y _ ne
    simp [Ne.symm ne]
  · simp

omit [Fintype A] in
/-- Resampling a coordinate conditionally preserves its joint law with the
conditioning variable. -/
theorem draw_copy (c : Ω → B) :
    margin (fun w ↦ (w.2, f w.1))
      (p.withDraw f (fun a ↦ pushLaw c (p.condition f a))).prob =
    margin (fun x ↦ (c x, f x)) p.prob := by
  funext ⟨b, a⟩
  rw [draw_atom p f _ f id (fun _ ↦ rfl), conditional_margin]
  rfl

end
end CsirmazAudit.FiniteLaw
