import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Galileo's Impossible Race. The bottom of each wire is (0,0) in its own
vertical plane. Starting from (x,h) on the rim, h positive, a slider moves
along (-x,-h). The only tangential force is the projection of gravity.
The fraction of the chord already traversed is q, so that the physical
velocity is q' • (-x,-h). We study the path up to first arrival.
-/
namespace Galileo
noncomputable section

def Rim (R x h : ℝ) : Prop := x^2 + (h-R)^2 = R^2 ∧ 0 < h
def acc (x h g : ℝ) := g*h/(x^2+h^2)
def q (x h g t : ℝ) := acc x h g / 2 * (t*t)
def speedFraction (x h g t : ℝ) := acc x h g * t
def finish (R g : ℝ) := Real.sqrt (4*R/g)
def radius (R g t : ℝ) := R - g*t^2/4

variable {R g x h : ℝ}

theorem evolution (t : ℝ) :
    q x h g 0 = 0 ∧ speedFraction x h g 0 = 0 ∧
    HasDerivAt (q x h g) (speedFraction x h g t) t ∧
    HasDerivAt (speedFraction x h g) (acc x h g) t := by
  refine ⟨by simp [q], by simp [speedFraction], ?_, ?_⟩
  · unfold q speedFraction
    convert ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (acc x h g / 2) using 1
    ring
  · simpa [speedFraction] using (hasDerivAt_id' t).const_mul (acc x h g)

/-- Net acceleration minus gravitational acceleration is perpendicular
to (x,h), i.e. an ideal constraint force per unit mass. -/
theorem normal_reaction (hh : 0 < h) :
    (-acc x h g*x)*x + (-acc x h g*h + g)*h = 0 := by
  have hp : 0 < x^2+h^2 := by positivity
  unfold acc
  field_simp
  ring

theorem energy (hh : 0 < h) (t : ℝ) :
    (speedFraction x h g t)^2 * (x^2+h^2)/2 = g*(h*q x h g t) := by
  have hp : 0 < x^2+h^2 := by positivity
  unfold speedFraction q acc
  field_simp
  ring

theorem common_fraction (hR : 0 < R) (hc : Rim R x h) (t : ℝ) :
    q x h g t = g*t^2/(4*R) := by
  have hh := hc.2
  have he : x^2+h^2 = 2*R*h := by nlinarith [hc.1]
  unfold q acc
  rw [he]
  field_simp
  ring

theorem first_arrival (hR : 0 < R) (hg : 0 < g) (hc : Rim R x h) :
    0 < finish R g ∧ q x h g (finish R g) = 1 ∧
    ∀ t : ℝ, 0 ≤ t → t < finish R g → 0 ≤ q x h g t ∧ q x h g t < 1 := by
  have ht : 0 < finish R g := by unfold finish; positivity
  have hf : finish R g ^ 2 = 4*R/g := Real.sq_sqrt (by positivity)
  refine ⟨ht, ?_, ?_⟩
  · rw [common_fraction hR hc, hf]
    field_simp
  · intro t ht0 ht1
    rw [common_fraction hR hc]
    have hsq : t^2 < finish R g ^ 2 := by nlinarith
    rw [hf, lt_div_iff₀ hg] at hsq
    refine ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < 4*R)).mpr ?_⟩
    linarith

/-- The projected circle has center (0,r) and radius r. -/
theorem shrinking_circle (hR : 0 < R) (hc : Rim R x h) (t : ℝ) :
    ((1-q x h g t)*x)^2 + ((1-q x h g t)*h - radius R g t)^2 =
      radius R g t ^ 2 := by
  have hr : radius R g t = (1-q x h g t)*R := by
    rw [common_fraction hR hc]
    unfold radius
    field_simp
    ring
  rw [hr]
  linear_combination (1-q x h g t)^2 * hc.1

theorem clock (hR : 0 < R) (hg : 0 < g) (hc : Rim R x h) (u : ℝ) :
    q x h g (u*finish R g) = u^2 ∧ radius R g (u*finish R g) = R*(1-u^2) := by
  have hf : finish R g ^ 2 = 4*R/g := Real.sq_sqrt (by positivity)
  rw [common_fraction hR hc]
  unfold radius
  rw [mul_pow, hf]
  constructor
  · field_simp
  · field_simp
    ring

theorem strict_contraction (hg : 0 < g) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    radius R g t < radius R g s := by
  have hsquare : s^2 < t^2 := by nlinarith
  unfold radius
  linarith [mul_lt_mul_of_pos_left hsquare hg]

theorem film_frame (hc : Rim 1 x h) (k : ℕ) (hk : k ≤ 720) :
    let u : ℝ := (k : ℝ)/720
    let t := u * finish 1 (981/100)
    q x h (981/100) t = u^2 ∧ radius 1 (981/100) t = 1-u^2 ∧
    0 ≤ radius 1 (981/100) t := by
  have hu : (k : ℝ) ≤ 720 := by exact_mod_cast hk
  have hc' := clock (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 981/100) hc ((k : ℝ)/720)
  dsimp only
  rw [hc'.1, hc'.2, one_mul]
  have hl : (0:ℝ) ≤ k := by positivity
  refine ⟨rfl, rfl, ?_⟩
  nlinarith

/-- A 0.28 m minimum lane spacing exceeds the 0.122 m diameter.
The other coordinates are arbitrary, including at projected overlap. -/
theorem lane_clearance (dx dy dz : ℝ) (hy : 7/25 ≤ |dy|) :
    (2 * (61/1000 : ℝ))^2 < dx^2 + dy^2 + dz^2 := by
  have hy2 : (7/25 : ℝ)^2 ≤ dy^2 := by
    rw [← sq_abs dy]
    nlinarith
  nlinarith [sq_nonneg dx, sq_nonneg dz]

theorem finish_seconds :
    6385/10000 < finish 1 (981/100) ∧ finish 1 (981/100) < 6386/10000 := by
  have hf : finish 1 (981/100) ^ 2 = 4*1/(981/100) := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ finish 1 (981/100) := Real.sqrt_nonneg _
  constructor <;> nlinarith

#print axioms lane_clearance
#print axioms finish_seconds
#print axioms strict_contraction
#print axioms film_frame

theorem installation :
    Rim 1 (-4/5) (2/5) ∧ Rim 1 (-24/25) (32/25) ∧ Rim 1 0 2 ∧
    Rim 1 (4/5) (8/5) ∧ Rim 1 (24/25) (18/25) := by
  norm_num [Rim]

#print axioms evolution
#print axioms normal_reaction
#print axioms energy
#print axioms common_fraction
#print axioms first_arrival
#print axioms shrinking_circle
#print axioms clock
#print axioms installation
end
end Galileo
