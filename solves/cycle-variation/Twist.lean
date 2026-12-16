import Double
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


def turn (p : Space) : Space := (p.2.1,p.2.2.1,p.2.2.2,1-p.1)

lemma turnLaw : MeasurePreserving turn law law := by
  have h := (mc.comp (mb.comp ma)).comp (flipLaw.prod (MeasurePreserving.id (unif.prod pairLaw)))
  exact h

lemma turned {g : Space → ℝ} {r : ℝ} (h : HasMean g r) : HasMean (fun p => g (turn p)) r := by
  refine ⟨turnLaw.integrable_comp_of_integrable h.int,?_⟩
  have e := integral_map turnLaw.measurable.aemeasurable
    (show AEStronglyMeasurable g (Measure.map turn law) by rw [turnLaw.map_eq]; exact h.int.aestronglyMeasurable)
  rw [turnLaw.map_eq] at e
  exact e.symm.trans h.eq

def step (a b : Bool) : ℝ := if a = b then 0 else 1
def path (a b c d e : Bool) : ℝ := step a b + step b c + step c d + step d e

theorem parity (a b c d e : Bool) : path a b c d e + step a e ≤ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> norm_num [path,step]

def moves (F : RealRule) (p : Space) : ℝ :=
  path (A F p) (D F p) (D F (turn p)) (D F (turn (turn p))) (D F (turn (turn (turn p))))

variable {F : RealRule}

lemma mean_edge (h : BorelRule F) :
    HasMean (fun p => step (A F p) (D F p)) (2 * prob F) := by
  have r := ((HasMean.const 1).sub (prodInt (mA h) (mD h))).scale (1/2)
  rw [ipAD h,show (1:ℝ)/2*(1-(1-4*prob F)) = 2*prob F by ring] at r
  apply r.congr
  intro p
  cases A F p <;> cases D F p <;> norm_num [step,spin]

theorem mean_moves (h : BorelRule F) : HasMean (moves F) (8 * prob F) := by
  have r := mean_edge h
  have g := ((r.add (turned r)).add (turned (turned r))).add (turned (turned (turned r)))
  rw [show 2*prob F + 2*prob F + 2*prob F + 2*prob F = 8*prob F by ring] at g
  exact g

def opposite (F : RealRule) (p : Space) := step (A F p) (D F (turn (turn (turn p))))

theorem reflected_bound (h : BorelRule F) :
    8*prob F + mean (opposite F) ≤ 4 := by
  have m := (mD h).comp (turnLaw.measurable.comp (turnLaw.measurable.comp turnLaw.measurable))
  have ho : HasMean (opposite F) (mean (opposite F)) :=
    twoInt (mA h) m step (by intro a b; cases a <;> cases b <;> norm_num [step])
  exact ((mean_moves h).add ho).le (HasMean.const 4) (fun p => parity _ _ _ _ _)

#print axioms reflected_bound

theorem asymmetry (h : BorelRule F) (hb : 0.758841614915536 < 2*prob F) :
    0.035366459662144 < 1 - mean (opposite F) := by
  linarith only [reflected_bound h,hb]
#print axioms asymmetry
end
end NestedCut.Four.Rect
