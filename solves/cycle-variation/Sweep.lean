import Opposite
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


variable {F : RealRule}

lemma sec1 (h : BorelRule F) (y z : ℝ) : Measurable (fun x => F x y z) :=
  h.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
lemma sec2 (h : BorelRule F) (x z : ℝ) : Measurable (fun y => F x y z) :=
  h.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
lemma sec3 (h : BorelRule F) (x y : ℝ) : Measurable (F x y) :=
  h.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

def c1 (F : RealRule) : RealRule := fun x y z => lo (mass (fun u => F u y z)) x
def c2 (F : RealRule) : RealRule := fun x y z => hi (mass (fun u => F x u z)) y
def c3 (F : RealRule) : RealRule := fun x y z => lo (mass (F x y)) z

abbrev Tri := ℝ × ℝ × ℝ

lemma borel1 (h : BorelRule F) : BorelRule (c1 F) := by
  have he : Measurable (fun p : Tri => mass (fun u => F u p.2.1 p.2.2)) :=
    mMass (F:=fun p : Tri => fun u => F u p.2.1 p.2.2)
      (h.comp (measurable_snd.prodMk measurable_fst.snd))
  exact Measurable.ite (measurableSet_le measurable_fst he) measurable_const measurable_const

lemma borel2 (h : BorelRule F) : BorelRule (c2 F) := by
  have he : Measurable (fun p : Tri => mass (fun u => F p.1 u p.2.2)) :=
    mMass (F:=fun p : Tri => fun u => F p.1 u p.2.2)
      (h.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)))
  exact Measurable.ite (measurableSet_lt (measurable_const.sub he) measurable_snd.fst)
    measurable_const measurable_const

lemma borel3 (h : BorelRule F) : BorelRule (c3 F) := by
  have he : Measurable (fun p : Tri => mass (F p.1 p.2.1)) :=
    mMass (F:=fun p : Tri => F p.1 p.2.1)
      (h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
  exact Measurable.ite (measurableSet_le measurable_snd.snd he) measurable_const measurable_const

def Sorted (F : RealRule) := ∀ {x y z i j k : ℝ}, x ≤ i → j ≤ y → z ≤ k →
  F i j k = true → F x y z = true

def compress (F : RealRule) := c3 (c2 (c1 F))

lemma sorted (hf : BorelRule F) : Sorted (compress F) := by
  intro x y z i j k hx hy hz h
  simp only [compress,c3,lo,ite_eq_left_iff, Bool.false_eq_true,imp_false,not_not] at h ⊢
  apply hz.trans
  apply h.trans
  refine mass_mono (sec3 (borel2 (borel1 hf)) _ _) (sec3 (borel2 (borel1 hf)) _ _) ?_
  intro u hu
  simp [c2,hi] at hu ⊢
  have hp : mass (fun a => c1 F i a u) ≤ mass (fun a => c1 F x a u) := by
    apply mass_mono (sec2 (borel1 hf) _ _) (sec2 (borel1 hf) _ _)
    intro a
    simp [c1,lo]
    exact fun hh => hx.trans hh
  linarith

lemma compressed (hf : BorelRule F) : BorelRule (compress F) :=
  borel3 (borel2 (borel1 hf))

end
end NestedCut.Four.Rect
