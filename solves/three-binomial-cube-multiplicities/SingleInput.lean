/- Apache-2.0. See CREDITS.md. Adapted from Aargau's L_gct_234.lean
at b268b4137498b0089b15f32291548d70d2311028, lines 398-445, 796-821,
881-946. The four necessary equations have been separated from the
ten-moment exclusion. Only degrees zero through seven are used below.
The rational obstruction and multiplicity conclusion are added here. -/
import EqualMean
import Mathlib.Tactic.NormNum.IsSquare

namespace PEqualNP.Outside.L_gct_234
open scoped BigOperators
namespace SparseCubes
open Polynomial
noncomputable section


def Arm.vanWeight (g : Arm) (r : ℝ) := (g.leftMass r*((g.left:ℝ)-g.right))^3
def Arm.vanMean (g : Arm) : ℝ := 3*((g.left:ℝ)+g.right)/2
def Arm.vanVariance (g : Arm) : ℝ := ((g.left:ℝ)-g.right)^2/4

theorem centeredCubeMoment_raw (n : ℕ) (hn : n≤9) (s v : ℝ) :
    Chart.rawMoment 0 v s n = centeredCubeMoment n s v := by
  interval_cases n <;> norm_num [Chart.rawMoment,centeredCubeMoment] <;> ring

theorem arm_vanMoment (g : Arm) (r t : ℝ) (hg : g.leftMass r+g.rightMass r=0)
    (n : ℕ) (hn : n≤6) :
    moment (3*t) r (n+3) (g.poly^3) = g.vanWeight r*
      (((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3))*uniformCubeMoment n (g.vanMean-3*t) g.vanVariance := by
  have hr : g.rightMass r = -g.leftMass r := by linarith
  rw [moment_arm_cube,hr]
  interval_cases n <;> norm_num [cubeFour,Arm.vanWeight,Arm.vanMean,Arm.vanVariance,uniformCubeMoment] <;> ring

theorem arm_vanMoment_low (g : Arm) (r t : ℝ) (hg : g.leftMass r+g.rightMass r=0)
    (n : ℕ) (hn : n<3) : moment (3*t) r n (g.poly^3)=0 := by
  have hr : g.rightMass r = -g.leftMass r := by linarith
  rw [moment_arm_cube,hr]
  interval_cases n <;> simp [cubeFour] <;> ring

/- The first four necessary equations already leave only a quadratic. -/
set_option maxHeartbeats 4000000 in

theorem first_four_conditions (h d v m b : ℝ) (hd : d ≠ 0) (hv : v ≠ 0)
    (H : ∀ n : ℕ, n ≤ 4 → centeredCubeMoment (n+3) (h+d) v -
      centeredCubeMoment (n+3) (h-d) v =
      v*d*((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3)*uniformCubeMoment n m b) :
    h = 0 ∧ 816*(v/d^2)^2-844*(v/d^2)-1=0 := by
  have eqn (n : ℕ) (hn : n ≤ 4) := H n hn
  have H1 := eqn 1 (by decide)
  have H2 := eqn 2 (by decide)
  have H3 := eqn 3 (by decide)
  have H4 := eqn 4 (by decide)
  norm_num [centeredCubeMoment,uniformCubeMoment] at H1 H2 H3 H4
  have recover {x : ℝ} (hx : v*d*x=0) : x=0 :=
    (mul_eq_zero.mp hx).resolve_left (mul_ne_zero hv hd)
  have hm : m=h/2 := by
    apply sub_eq_zero.mp
    apply recover
    linear_combination -H1/24
  subst m
  have hb : b=(d^2+3*h^2+22*v)/10-(h/2)^2 := by
    apply sub_eq_zero.mp
    apply recover
    linear_combination -H2/60
  subst b
  have h3 : h*(d^2+40*v)=0 := by apply recover; linear_combination H3/6
  have hh : h=0 := by
    rcases mul_eq_zero.mp h3 with h0|h0
    · exact h0
    · have vv : v= -d^2/40 := by linarith
      subst v
      have h4 : 18549*d^4+14720*d^2*h^2+400*h^4=0 := by
        apply recover
        linear_combination -(5000:ℝ)/3 * H4
      have hpos : 0 < 18549*d^4+14720*d^2*h^2+400*h^4 := by
        have hd4 : 0 < d^4 := by positivity
        positivity
      linarith
  subst h
  let u := v/d^2
  have hu : v=u*d^2 := by dsimp [u]; field_simp
  rw [hu] at H4
  have dropPower (n : ℕ) (z : ℝ) (hz : v*d*d^n*z=0) : z=0 :=
    (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hv hd) (pow_ne_zero _ hd))
  have ce : 816*u^2-844*u-1=0 := by
    apply dropPower 4
    rw [hu]
    linear_combination -(50:ℝ)/27 * H4
  exact ⟨rfl, ce⟩

private theorem obstruction (z : ℚ) (hz : 816 * z^2 - 844*z - 1 = 0) : False := by
  have nonsquare : ¬IsSquare (715600 : ℚ) := by norm_num
  apply nonsquare
  refine ⟨1632*z - 844, ?_⟩
  linear_combination -3264 * hz

theorem reflected_skews (a b : Arm) (r : ℝ)
    (he : b.mean r = a.mean r)
    (hh : (a.skew r + b.skew r)/2 = 0) :
    ∃ z : ℚ, (z : ℝ) = a.variance r / ((a.skew r - b.skew r)/2)^2 := by
  let M : ℚ := ((a.left : ℚ) + a.right + b.left + b.right) / 4
  let D : ℚ := ((a.left : ℚ) + a.right - b.left - b.right) / 2
  have m : (M : ℝ) = a.mean r := by
    unfold Arm.skew at hh
    dsimp [M]
    push_cast
    linarith
  have d : (D : ℝ) = (a.skew r - b.skew r)/2 := by
    dsimp [D, Arm.skew]
    push_cast
    rw [he]
    ring
  refine ⟨-((a.left : ℚ) - M) * ((a.right : ℚ) - M) / D^2, ?_⟩
  rw [pow_two]
  push_cast
  rw [m, d, pow_two]
  congr 1
  dsimp [Arm.variance, Arm.mean]
  ring

theorem single_input_excludes_eight (a b c : Arm) (u v w r : ℝ)
    (ha : a.leftMass r+a.rightMass r≠0) (hb : b.leftMass r+b.rightMass r≠0)
    (hc : c.leftMass r+c.rightMass r=0)
    (hu : u≠0) (hv : v≠0) (hw : w*c.vanWeight r≠0)
    (H : ∀ n : ℕ, n<8 → ∀ t : ℝ, u*moment (3*t) r n (a.poly^3) +
        v*moment (3*t) r n (b.poly^3) + w*moment (3*t) r n (c.poly^3)=0) : False := by
  let A := u*(a.leftMass r + a.rightMass r)^3
  let B := v*(b.leftMass r + b.rightMass r)^3
  let C := w*c.vanWeight r
  have hA : A≠0 := mul_ne_zero hu (pow_ne_zero _ ha)
  have hB : B≠0 := mul_ne_zero hv (pow_ne_zero _ hb)
  have raw (n : ℕ) (hn : n<8) (t : ℝ) :
      A*Chart.rawMoment (a.mean r-t) (a.variance r) (a.skew r) n +
      B*Chart.rawMoment (b.mean r-t) (b.variance r) (b.skew r) n +
      w*moment (3*t) r n (c.poly^3)=0 := by
    have e := H n hn t
    rw [arm_normalized a r t n ha,arm_normalized b r t n hb] at e
    dsimp [A,B]; linear_combination e
  have h0 := raw 0 (by decide) 0
  rw [arm_vanMoment_low _ _ _ hc _ (by decide)] at h0
  simp only [Chart.rawMoment, mul_one,mul_zero,add_zero] at h0
  have Bval : B= -A := by linarith
  have h1 := raw 1 (by decide) 0
  rw [arm_vanMoment_low _ _ _ hc _ (by decide),Bval] at h1
  simp only [Chart.rawMoment, sub_zero,mul_zero,add_zero] at h1
  have sameMean : b.mean r=a.mean r := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hA
    linear_combination -h1/3
  have centered (n : ℕ) (hn : n<8) :
      A*centeredCubeMoment n (a.skew r) (a.variance r) -
      A*centeredCubeMoment n (b.skew r) (b.variance r) +
      w*moment (3*a.mean r) r n (c.poly^3)=0 := by
    have e := raw n hn (a.mean r)
    rw [Bval,sameMean] at e
    simp only [sub_self,centeredCubeMoment_raw n (by omega)] at e
    linear_combination e
  have h2 := centered 2 (by decide)
  rw [arm_vanMoment_low _ _ _ hc _ (by decide)] at h2
  simp only [centeredCubeMoment,mul_zero,add_zero] at h2
  have sameVar : b.variance r=a.variance r := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hA
    linear_combination -h2/3
  let h := (a.skew r+b.skew r)/2
  let d := (a.skew r-b.skew r)/2
  have sa : h+d=a.skew r := by dsimp [h,d]; ring
  have sb : h-d=b.skew r := by dsimp [h,d]; ring
  have e3 := centered 3 (by decide)
  rw [arm_vanMoment _ _ _ hc 0 (by decide),sameVar] at e3
  norm_num [centeredCubeMoment,uniformCubeMoment] at e3
  have relation : C = -A*(a.variance r)*d := by dsimp [C,d]; linear_combination e3/6
  have hd : d≠0 := by
    intro h0
    exact hw (show C=0 by rw [relation,h0,mul_zero])
  have hvar : a.variance r ≠ 0 := by
    intro h0
    exact hw (show C = 0 by rw [relation, h0, mul_zero, zero_mul])
  suffices H' : ∀ n : ℕ, n ≤ 4 → centeredCubeMoment (n+3) (h+d) (a.variance r) -
      centeredCubeMoment (n+3) (h-d) (a.variance r) =
      (a.variance r)*d*((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3)*
      uniformCubeMoment n (c.vanMean-3*a.mean r) c.vanVariance by
    obtain ⟨hh,hp⟩ := first_four_conditions h d (a.variance r)
      (c.vanMean-3*a.mean r) c.vanVariance hd hvar H'
    obtain ⟨z,hz⟩ := reflected_skews a b r sameMean hh
    have hz' : (z : ℝ) = a.variance r / d^2 := hz
    rw [← hz'] at hp
    apply obstruction z
    apply Rat.cast_injective (α := ℝ)
    rw [pow_two]
    push_cast
    rw [pow_two] at hp
    exact hp
  intro n hn
  have e := centered (n+3) (by omega)
  rw [arm_vanMoment _ _ _ hc n (by omega),sameVar] at e
  rw [sa,sb]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left hA
  dsimp [C] at relation
  linear_combination e -
    (((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3)*uniformCubeMoment n (c.vanMean-3*a.mean r) c.vanVariance)*relation

#print axioms first_four_conditions
#print axioms single_input_excludes_eight

end
end SparseCubes
end PEqualNP.Outside.L_gct_234
