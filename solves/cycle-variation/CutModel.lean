import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Definitions from Nested cutoffs for one-round cycle coloring, preprint v2.
    The constant rule witnesses nonemptiness independently of any construction. -/
namespace NestedCut
open MeasureTheory
noncomputable section

def oneZero (a b : Bool) : ℤ := if a = true ∧ b = false then 1 else 0
abbrev RealRule := ℝ → ℝ → ℝ → Bool
def BorelRule (F : RealRule) : Prop :=
  Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
def prob (F : RealRule) : ℝ :=
  ∫ w in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    (oneZero (F w x y) (F x y z) : ℝ)
def lambda3 : ℝ := sSup {v : ℝ | ∃ F : RealRule, BorelRule F ∧ prob F = v}

lemma nonempty_model : {v : ℝ | ∃ F : RealRule, BorelRule F ∧ prob F = v}.Nonempty :=
  ⟨_, fun _ _ _ => false, measurable_const, rfl⟩
end
end NestedCut
