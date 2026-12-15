import CutModel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Sqrt
namespace NestedCut.Four
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


abbrev Space := ℝ × ℝ × ℝ × ℝ
def unif : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure unif := by
  constructor
  simp [unif, Real.volume_Ioc]

abbrev pairLaw := unif.prod unif
abbrev law := unif.prod (unif.prod pairLaw)
def mean (g : Space → ℝ) := ∫ x, g x ∂law

def group : ((ℝ × ℝ) × ℝ × ℝ) ≃ᵐ Space := MeasurableEquiv.prodAssoc
lemma grouping : MeasurePreserving group (pairLaw.prod pairLaw) law :=
  measurePreserving_prodAssoc unif unif pairLaw

def swapA : Space → Space := fun p => (p.2.1,p.1,p.2.2)
def swapB : Space → Space := fun p => (p.1,p.2.2.1,p.2.1,p.2.2.2)
def swapC : Space → Space := fun p => (p.1,p.2.1,p.2.2.2,p.2.2.1)

lemma front {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ] :
    MeasurePreserving (fun p : ℝ × ℝ × α => (p.2.1,p.1,p.2.2))
      (unif.prod (unif.prod μ)) (unif.prod (unif.prod μ)) := by
  have a := measurePreserving_prodAssoc unif unif μ
  have s : MeasurePreserving Prod.swap pairLaw pairLaw := Measure.measurePreserving_swap
  exact a.comp ((s.prod (MeasurePreserving.id μ)).comp a.symm)

lemma ma : MeasurePreserving swapA law law := front pairLaw
lemma mb : MeasurePreserving swapB law law := (MeasurePreserving.id unif).prod (front unif)
lemma mc : MeasurePreserving swapC law law := by
  have s : MeasurePreserving Prod.swap pairLaw pairLaw := Measure.measurePreserving_swap
  exact (MeasurePreserving.id unif).prod ((MeasurePreserving.id unif).prod s)

lemma exchange {f : Space → Space} (hf : MeasurePreserving f law law)
    (hi : Function.Involutive f) (g : Space → ℝ) : mean (fun a => g (f a)) = mean g := by
  let e : Space ≃ᵐ Space := ⟨⟨f,f,hi,hi⟩,hf.measurable,hf.measurable⟩
  exact MeasurePreserving.integral_comp' (f:=e) hf g

lemma lawA (g : Space → ℝ) : mean (fun a => g (swapA a)) = mean g :=
  exchange ma (fun _ => rfl) g
lemma lawB (g : Space → ℝ) : mean (fun a => g (swapB a)) = mean g :=
  exchange mb (fun _ => rfl) g
lemma lawC (g : Space → ℝ) : mean (fun a => g (swapC a)) = mean g :=
  exchange mc (fun _ => rfl) g

lemma to_iterated {g : Space → ℝ} (hg : Integrable g law) :
    mean g = ∫ w, ∫ x, ∫ y, ∫ z, g (w,x,y,z) ∂unif ∂unif ∂unif ∂unif := by
  unfold mean
  rw [integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with w hw
  rw [integral_prod _ hw]
  apply integral_congr_ae
  filter_upwards [hw.prod_right_ae] with x hx
  rw [integral_prod _ hx]

def quad (h : ℝ → ℝ → ℝ → ℝ) (p : Space) :=
  h p.1 p.2.1 p.2.2.1 * h p.1 p.2.1 p.2.2.2

def energy (h : ℝ → ℝ → ℝ → ℝ) :=
  ∫ p : ℝ × ℝ, (∫ z, h p.1 p.2 z ∂unif)^2 ∂pairLaw

lemma energy_eq {h : ℝ → ℝ → ℝ → ℝ} (hi : Integrable (quad h) law) :
    mean (quad h) = energy h := by
  unfold mean energy
  have hj : Integrable (fun u => quad h (group u)) (pairLaw.prod pairLaw) :=
    grouping.integrable_comp_of_integrable hi
  rw [← grouping.integral_comp' (quad h), integral_prod _ hj]
  apply integral_congr_ae
  filter_upwards with p
  rw [sq]
  exact integral_prod_mul (μ:=unif) (ν:=unif) (h p.1 p.2) (h p.1 p.2)

lemma energy_nonneg (h : ℝ → ℝ → ℝ → ℝ) : 0 ≤ energy h :=
  integral_nonneg fun _ => sq_nonneg _

end
end NestedCut.Four
