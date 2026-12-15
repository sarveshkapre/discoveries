import Law
import Mathlib.Tactic.Linarith
namespace NestedCut.Four
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


abbrev Signal := Space → Bool
def spin (a : Bool) : ℝ := if a then 1 else -1
def ip (a b : Signal) := mean (fun p => spin (a p) * spin (b p))

structure HasMean (f : Space → ℝ) (v : ℝ) : Prop where
  int : Integrable f law
  eq : mean f = v

namespace HasMean
variable {f g : Space → ℝ} {x y : ℝ}

lemma add (a : HasMean f x) (b : HasMean g y) :
    HasMean (fun p => f p + g p) (x + y) := by
  refine ⟨a.int.add b.int, ?_⟩
  rw [← a.eq, ← b.eq]
  exact integral_add a.int b.int

lemma sub (a : HasMean f x) (b : HasMean g y) :
    HasMean (fun p => f p - g p) (x - y) := by
  refine ⟨a.int.sub b.int, ?_⟩
  rw [← a.eq, ← b.eq]
  exact integral_sub a.int b.int

lemma scale (a : HasMean f x) (r : ℝ) :
    HasMean (fun p => r * f p) (r * x) := by
  refine ⟨a.int.const_mul r, ?_⟩
  rw [← a.eq]
  exact integral_const_mul r f

lemma const (r : ℝ) : HasMean (fun _ => r) r :=
  ⟨integrable_const _, by simp [mean]⟩

lemma congr (a : HasMean f x) (h : ∀ p, f p = g p) : HasMean g x := funext h ▸ a

lemma le (a : HasMean f x) (b : HasMean g y) (h : ∀ p, f p ≤ g p) : x ≤ y := by
  rw [← a.eq, ← b.eq]
  exact integral_mono a.int b.int h
end HasMean

lemma bitInt {a : Signal} (ha : Measurable a) :
    HasMean (fun p => spin (a p)) (mean (fun p => spin (a p))) := by
  refine ⟨Integrable.of_bound ((measurable_of_countable spin).comp ha).aestronglyMeasurable
    1 ?_, rfl⟩
  filter_upwards with p
  change ‖spin (a p)‖ ≤ 1
  cases a p <;> norm_num [spin]

lemma twoInt {a b : Signal} (ha : Measurable a) (hb : Measurable b)
    (g : Bool → Bool → ℝ) (h : ∀ u v, ‖g u v‖ ≤ 1) :
    HasMean (fun p => g (a p) (b p)) (mean (fun p => g (a p) (b p))) := by
  have hm : Measurable (fun p => g (a p) (b p)) :=
    (measurable_of_countable (fun t : Bool × Bool => g t.1 t.2)).comp (ha.prodMk hb)
  exact ⟨Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall (fun _ => h _ _)),rfl⟩

lemma prodInt {a b : Signal} (ha : Measurable a) (hb : Measurable b) :
    HasMean (fun p => spin (a p) * spin (b p)) (ip a b) :=
  twoInt ha hb (fun u v => spin u * spin v) (by intro u v; cases u <;> cases v <;> norm_num [spin])

lemma ip_symm (a b : Signal) : ip a b = ip b a := by
  simp only [ip, mul_comm]

lemma path2 {a b d : Signal} (ha : Measurable a) (hb : Measurable b) (hd : Measurable d) :
    ip a b + ip b d ≤ 1 + ip a d := by
  refine ((prodInt ha hb).add (prodInt hb hd)).le
    ((HasMean.const 1).add (prodInt ha hd)) ?_
  intro p
  cases a p <;> cases b p <;> cases d p <;> norm_num [spin]

lemma path3 {a b c d : Signal} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d) :
    ip a b + ip b c + ip c d ≤ 2 + ip a d := by
  linarith only [path2 ha hb hc, path2 ha hc hd]

end
end NestedCut.Four
