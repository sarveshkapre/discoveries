/- Apache-2.0. See CREDITS.md and LICENSE.
Aargau, L-gct-234, lines 1 through 722 with closing namespace markers added.
https://github.com/open-goat/pequalnp-proofs/blob/b268b4137498b0089b15f32291548d70d2311028/lean/PEqualNP/Outside/L_gct_234.lean
Only the part used by the seven-moment argument is included. -/
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace PEqualNP.Outside.L_gct_234
namespace SparseCubes
open Polynomial
open scoped BigOperators

noncomputable section


def euler (z : ℝ) (P : ℝ[X]) : ℝ[X] := X * derivative P - C z * P

def moment (z r : ℝ) : ℕ → ℝ[X] → ℝ
  | 0, P => P.eval r
  | n+1, P => moment z r n (euler z P)

theorem euler_add (z : ℝ) (P Q : ℝ[X]) : euler z (P+Q) = euler z P + euler z Q := by
  simp only [euler, map_add, mul_add]
  ring

theorem euler_C_mul (z t : ℝ) (P : ℝ[X]) : euler z (C t * P) = C t * euler z P := by
  simp only [euler, derivative_C_mul]
  ring

theorem moment_add (z r : ℝ) (n : ℕ) (P Q : ℝ[X]) :
    moment z r n (P+Q) = moment z r n P + moment z r n Q := by
  induction n generalizing P Q with
  | zero => simp [moment]
  | succ n ih => simp only [moment, euler_add, ih]

theorem moment_C_mul (z r : ℝ) (n : ℕ) (t : ℝ) (P : ℝ[X]) :
    moment z r n (C t * P) = t * moment z r n P := by
  induction n generalizing P with
  | zero => simp [moment]
  | succ n ih => simp only [moment, euler_C_mul, ih]

theorem moment_zero (z r : ℝ) (n : ℕ) : moment z r n 0 = 0 := by
  simpa using moment_C_mul z r n 0 0

theorem moment_sum {ι : Type*} (z r : ℝ) (n : ℕ) (I : Finset ι) (P : ι → ℝ[X]) :
    moment z r n (∑ i ∈ I, P i) = ∑ i ∈ I, moment z r n (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [moment_zero]
  | insert i I hi ih => simp [hi, moment_add, ih]

theorem euler_term (z t : ℝ) (k : ℕ) :
    euler z (C t * X^k) = C ((k:ℝ)-z) * (C t * X^k) := by
  cases k with
  | zero => simp [euler]
  | succ k =>
    rw [euler, derivative_C_mul_X_pow]
    simp only [Nat.add_one_sub_one, pow_succ,
      Nat.cast_succ, map_sub, map_add, map_mul, map_one]
    ring

theorem moment_term (z r t : ℝ) (k n : ℕ) :
    moment z r n (C t * X^k) = t * r^k * ((k:ℝ)-z)^n := by
  induction n with
  | zero => simp [moment]
  | succ n ih => rw [moment, euler_term, moment_C_mul, ih, pow_succ]; ring

theorem moment_eq_zero_of_dvd {P : ℝ[X]} (z r : ℝ) (n : ℕ)
    (h : (X - C r)^(n+1) ∣ P) : moment z r n P = 0 := by
  induction n generalizing P with
  | zero =>
    have h' : X - C r ∣ P := by simpa using h
    simpa [moment, Polynomial.IsRoot] using (dvd_iff_isRoot.mp h')
  | succ n ih =>
    apply ih
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
    · apply dvd_mul_of_dvd_right
      exact (pow_dvd_pow (X - C r) (by omega : n+1 ≤ n+1+1)).trans h

theorem moment_eq_zero_of_lt_rootMultiplicity (z r : ℝ) (P : ℝ[X]) {n : ℕ}
    (h : n < P.rootMultiplicity r) : moment z r n P = 0 :=
  moment_eq_zero_of_dvd z r n
    ((pow_dvd_pow (X-C r) h).trans (P.pow_rootMultiplicity_dvd r))

theorem moment_eq_support_sum (z r : ℝ) (n : ℕ) (P : ℝ[X]) :
    moment z r n P = ∑ k ∈ P.support, P.coeff k * r^k * ((k:ℝ)-z)^n := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [moment_sum, moment_term]


theorem eq_zero_of_moments (z r : ℝ) (hr : r ≠ 0) (P : ℝ[X])
    (h : ∀ n < P.support.card, moment z r n P = 0) : P = 0 := by
  classical
  let e := P.support.equivFin.symm
  let f (i : Fin P.support.card) : ℝ := ((e i).1:ℝ) - z
  let v (i : Fin P.support.card) : ℝ := P.coeff (e i).1 * r^(e i).1
  have hf : Function.Injective f := by
    intro i j hij
    have hcast : ((e i).1 : ℝ) = ((e j).1 : ℝ) := sub_left_inj.mp hij
    apply e.injective
    apply Subtype.ext
    exact_mod_cast hcast
  have hv : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf (by
    intro i
    have ha := h i i.isLt
    rw [moment_eq_support_sum, ← Finset.sum_attach] at ha
    rwa [show (∑ j, v j * f j ^ (i:ℕ)) = _ from
      Equiv.sum_comp e (fun k => P.coeff k.1 * r^k.1 * ((k.1:ℝ)-z)^(i:ℕ))])
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  by_cases hk : k ∈ P.support
  · have he := congrFun hv (e.symm ⟨k,hk⟩)
    simpa [v, hr] using he
  · simpa using (Polynomial.notMem_support_iff.mp hk)

theorem rootMultiplicity_lt_support_card (r : ℝ) (hr : r ≠ 0) (P : ℝ[X]) (hP : P ≠ 0) :
    P.rootMultiplicity r < P.support.card := by
  by_contra! h
  exact hP (eq_zero_of_moments 0 r hr P (fun n hn =>
    moment_eq_zero_of_lt_rootMultiplicity 0 r P (lt_of_lt_of_le hn h)))

end
end SparseCubes

namespace SparseCubes
open Polynomial
open scoped BigOperators
noncomputable section

abbrev Arm := ℕ × ℕ × ℝ × ℝ
abbrev Arm.left (g : Arm) := g.1
abbrev Arm.right (g : Arm) := g.2.1
abbrev Arm.A (g : Arm) := g.2.2.1
abbrev Arm.B (g : Arm) := g.2.2.2

def Arm.poly (g : Arm) : ℝ[X] := C g.A * X^g.left + C g.B * X^g.right

theorem exists_arm_of_support_le_two (P : ℝ[X]) (h : P.support.card ≤ 2) :
    ∃ g : Arm, g.poly = P := by
  rcases (show P.support.card = 0 ∨ P.support.card = 1 ∨ P.support.card = 2 by omega) with h0|h1|h2
  · have hz : P = 0 := by simpa using h0
    exact ⟨⟨0,0,0,0⟩, by simp [Arm.poly,Arm.A,Arm.B,Arm.left,Arm.right, hz]⟩
  · obtain ⟨k,hk⟩ := Finset.card_eq_one.mp h1
    refine ⟨⟨k,0,P.coeff k,0⟩, ?_⟩
    simpa [Arm.poly,Arm.A,Arm.B,Arm.left,Arm.right,hk] using P.as_sum_support_C_mul_X_pow.symm
  · obtain ⟨k,l,hkl,hkl'⟩ := Finset.card_eq_two.mp h2
    refine ⟨⟨k,l,P.coeff k,P.coeff l⟩, ?_⟩
    simpa [Arm.poly,Arm.A,Arm.B,Arm.left,Arm.right,hkl',hkl] using P.as_sum_support_C_mul_X_pow.symm

theorem arm_cube (g : Arm) : g.poly^3 =
    C (g.A^3) * X^(g.left+g.left+g.left) +
    C (3*g.A^2*g.B) * X^(g.left+g.left+g.right) +
    C (3*g.A*g.B^2) * X^(g.left+g.right+g.right) +
    C (g.B^3) * X^(g.right+g.right+g.right) := by
  simp only [Arm.poly,Arm.A,Arm.B,Arm.left,Arm.right, pow_add, map_mul, map_pow, map_ofNat]
  ring


def cubeFour (A B a b : ℝ) (n : ℕ) : ℝ :=
    A^3 * (3*a)^n + 3*A^2*B*(2*a+b)^n + 3*A*B^2*(a+2*b)^n + B^3*(3*b)^n

def Arm.leftMass (g : Arm) (r : ℝ) : ℝ := g.A*r^g.left
def Arm.rightMass (g : Arm) (r : ℝ) : ℝ := g.B*r^g.right

theorem moment_arm_cube (g : Arm) (r t : ℝ) (n : ℕ) :
    moment (3*t) r n (g.poly^3) =
    cubeFour (g.leftMass r) (g.rightMass r) ((g.left:ℝ)-t) ((g.right:ℝ)-t) n := by
  rw [arm_cube]
  simp only [moment_add, moment_term]
  simp only [cubeFour, Arm.leftMass, Arm.rightMass, pow_add,
    Nat.cast_add]
  ring

theorem support_add_card_le (P Q : ℝ[X]) :
    (P+Q).support.card ≤ P.support.card + Q.support.card :=
  (Finset.card_le_card Polynomial.support_add).trans (Finset.card_union_le _ _)

theorem support_one_term (a : ℝ) (k : ℕ) : (C a * X^k).support.card ≤ 1 := by
  simpa using Finset.card_le_card (Polynomial.support_C_mul_X_pow_subset k a)

theorem support_cube_le_four (g : Arm) : (g.poly^3).support.card ≤ 4 := by
  rw [arm_cube]
  calc
    _ ≤ _ := support_add_card_le _ _
    _ ≤ _ := Nat.add_le_add_right (support_add_card_le _ _) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (support_add_card_le _ _) _) _
    _ ≤ 4 := by
      have h := support_one_term
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _ _) (h _ _)) (h _ _)) (h _ _)

theorem support_C_mul_card_le (a : ℝ) (P : ℝ[X]) : (C a*P).support.card ≤ P.support.card := by
  apply Finset.card_le_card
  intro k hk
  contrapose! hk
  apply Polynomial.notMem_support_iff.mpr
  rw [Polynomial.coeff_C_mul, Polynomial.notMem_support_iff.mp hk, mul_zero]

theorem support_small_cube (P : ℝ[X]) (h : P.support.card ≤ 1) : (P^3).support.card ≤ 1 := by
  rcases (show P.support.card = 0 ∨ P.support.card = 1 by omega) with h0|h1
  · have hz : P = 0 := by simpa using h0
    simp [hz]
  · obtain ⟨k,hk⟩ := Finset.card_eq_one.mp h1
    have hP : P = monomial k (P.coeff k) := by simpa [hk] using P.as_sum_support
    conv_lhs => rw [hP, monomial_pow]
    simpa using Finset.card_le_card (Polynomial.support_monomial_subset (k*3) (P.coeff k^3))


theorem bound_of_one_small_input (s : Fin 3 → ℝ) (g : Fin 3 → ℝ[X])
    (hg : ∀ i, (g i).support.card ≤ 2) (hs : ∃ i, (g i).support.card ≤ 1)
    (hP : (∑ i, C (s i) * g i ^ 3) ≠ 0) (r : ℝ) (hr : 0 < r) :
    rootMultiplicity r (∑ i, C (s i) * g i ^ 3) ≤ 9 := by
  have each (i : Fin 3) : (C (s i)*g i^3).support.card ≤ 4 := by
    obtain ⟨a,ha⟩ := exists_arm_of_support_le_two (g i) (hg i)
    exact (support_C_mul_card_le _ _).trans (ha ▸ support_cube_le_four a)
  obtain ⟨i,hi⟩ := hs
  have small := (support_C_mul_card_le (s i) (g i ^ 3)).trans (support_small_cube (g i) hi)
  have card : (∑ j, C (s j) * g j^3).support.card ≤ 9 := by
    rw [Fin.sum_univ_three]
    have hab := support_add_card_le (C (s 0)*g 0^3) (C (s 1)*g 1^3)
    have hall := support_add_card_le (C (s 0)*g 0^3+C (s 1)*g 1^3) (C (s 2)*g 2^3)
    have h0 := each 0
    have h1 := each 1
    have h2 := each 2
    fin_cases i <;> dsimp at small <;> omega
  exact (rootMultiplicity_lt_support_card r hr.ne' _ hP).le.trans card

end
end SparseCubes

namespace SparseCubes.Chart


def rawMoment (x v s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 3*x
  | 2 => 9*x^2+3*v
  | 3 => 27*x^3+27*x*v+3*v*s
  | n+4 =>
    let t := 2*x+s
    let p := x^2+x*s-v
    let a := 3*t
    let o := 9*p
    let i := 2*t^2+p
    2*a*rawMoment x v s (n+3) - (a^2+o+i)*rawMoment x v s (n+2) +
      a*(o+i)*rawMoment x v s (n+1) - o*i*rawMoment x v s n

end SparseCubes.Chart

namespace SparseCubes
noncomputable section


theorem cubeFour_step (A B a b : ℝ) (n : ℕ) :
    cubeFour A B a b (n+4) =
      2*(3*(a+b))*cubeFour A B a b (n+3) -
      ((3*(a+b))^2 + 9*(a*b) + (2*(a+b)^2+a*b))*cubeFour A B a b (n+2) +
      (3*(a+b))*(9*(a*b)+(2*(a+b)^2+a*b))*cubeFour A B a b (n+1) -
      (9*(a*b))*(2*(a+b)^2+a*b)*cubeFour A B a b n := by
  simp only [cubeFour, pow_add]
  ring


theorem normalized_cubeFour (A a b : ℝ) (n : ℕ) :
    cubeFour A (1-A) a b n = Chart.rawMoment (A*a+(1-A)*b)
      (A*(1-A)*(a-b)^2) (a+b-2*(A*a+(1-A)*b)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => simp only [cubeFour, Chart.rawMoment]; ring
    | n+4 =>
      rw [cubeFour_step, Chart.rawMoment]
      simp only [show 2*(A*a+(1-A)*b)+(a+b-2*(A*a+(1-A)*b)) = a+b by ring,
        show (A*a+(1-A)*b)^2 + (A*a+(1-A)*b)*(a+b-2*(A*a+(1-A)*b)) -
          A*(1-A)*(a-b)^2 = a*b by ring]
      rw [ih (n+3) (by omega), ih (n+2) (by omega), ih (n+1) (by omega), ih n (by omega)]

theorem cubeFour_scale (k A B a b : ℝ) (n : ℕ) :
    cubeFour (k*A) (k*B) a b n = k^3*cubeFour A B a b n := by
  unfold cubeFour
  ring


def Arm.variance (g : Arm) (r : ℝ) : ℝ :=
  let t := g.leftMass r / (g.leftMass r + g.rightMass r)
  t*(1-t)*((g.left:ℝ)-g.right)^2

def Arm.mean (g : Arm) (r : ℝ) : ℝ :=
  let t := g.leftMass r / (g.leftMass r + g.rightMass r)
  t*g.left+(1-t)*g.right

def Arm.skew (g : Arm) (r : ℝ) : ℝ := (g.left:ℝ)+g.right-2*g.mean r

theorem arm_normalized (g : Arm) (r t : ℝ) (n : ℕ)
    (hne : g.leftMass r + g.rightMass r ≠ 0) :
    moment (3*t) r n (g.poly^3) =
      (g.leftMass r + g.rightMass r)^3 *
      Chart.rawMoment (g.mean r-t) (g.variance r) (g.skew r) n := by
  let L := g.leftMass r
  let R := g.rightMass r
  let a := L/(L+R)
  have hL : (L+R)*a=L := by dsimp [a,L,R]; field_simp
  have hR : (L+R)*(1-a)=R := by linear_combination -hL
  rw [moment_arm_cube]
  calc
    _ = cubeFour ((L+R)*a) ((L+R)*(1-a)) ((g.left:ℝ)-t) ((g.right:ℝ)-t) n := by rw [hL,hR]
    _ = _ := by
      rw [cubeFour_scale, normalized_cubeFour]
      apply congrArg ((L+R)^3 * ·)
      congr 1 <;> dsimp [Arm.mean, Arm.skew, Arm.variance, a, L, R] <;> ring

end
end SparseCubes

namespace SparseCubes

theorem mixtureWeights (u v w : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : u+v+w=0) :
    ∃ p : ℝ, p ≠ 0 ∧ 1-p ≠ 0 ∧
      ∀ a b c : ℝ, u*a+v*b+w*c = 0 → p*a+(1-p)*b=c := by
  refine ⟨-u/w, div_ne_zero (neg_ne_zero.mpr hu) hw, ?_, ?_⟩
  · intro h
    field_simp at h
    apply hv
    linarith
  · intro a b c h
    field_simp
    linear_combination -h + b*hs


theorem three_nodes (m x : Fin 3 → ℝ) (hm : ∀ i, m i ≠ 0)
    (hm0 : m 0+m 1+m 2=0) (hm1 : m 0*x 0+m 1*x 1+m 2*x 2=0) :
    (∀ i, x i = x 0) ∨ Function.Injective x := by
  have h01 (h : x 0=x 1) : x 2=x 0 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (hm 2)
    rw [← h] at hm1
    linear_combination hm1 - x 0*hm0
  have h02 (h : x 0=x 2) : x 1=x 0 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (hm 1)
    rw [← h] at hm1
    linear_combination hm1 - x 0*hm0
  have h12 (h : x 1=x 2) : x 0=x 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (hm 0)
    rw [← h] at hm1
    linear_combination hm1 - x 1*hm0
  by_cases a : x 0=x 1
  · exact Or.inl (by intro i; fin_cases i <;> first | rfl | exact a.symm | exact h01 a)
  by_cases b : x 0=x 2
  · exact (a (h02 b).symm).elim
  by_cases c : x 1=x 2
  · exact (a (h12 c)).elim
  right
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact (a hij).elim | exact (a hij.symm).elim | exact (b hij).elim | exact (b hij.symm).elim | exact (c hij).elim | exact (c hij.symm).elim

end SparseCubes

namespace SparseCubes


def centeredCubeMoment : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, _, _ => 0
  | 2, _, v => 3*v
  | 3, s, v => 3*s*v
  | 4, s, v => 3*v*(s^2 + 7*v)
  | 5, s, v => 3*s*v*(s^2 + 22*v)
  | 6, s, v => 3*v*(s^4 + 53*s^2*v + 61*v^2)
  | 7, s, v => 3*s*v*(s^4 + 116*s^2*v + 367*v^2)
  | 8, s, v => 3*v*(s^6 + 243*s^4*v + 1518*s^2*v^2 + 547*v^3)
  | 9, s, v => 3*s*v*(s^6 + 498*s^4*v + 5394*s^2*v^2 + 4924*v^3)
  | _, _, _ => 0


noncomputable def uniformCubeMoment : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, m, _ => m
  | 2, m, v => m^2+v
  | 3, m, v => m^3+3*m*v
  | 4, m, v => m^4+6*m^2*v+13*v^2/5
  | 5, m, v => m^5+10*m^3*v+13*m*v^2
  | 6, m, v => m^6+15*m^4*v+39*m^2*v^2+205*v^3/21
  | _, _, _ => 0

set_option maxHeartbeats 4000000 in

theorem oneVanish_excludes (h d v m b : ℝ) (hd : d ≠ 0) (hv : v ≠ 0)
    (H : ∀ n : ℕ, n ≤ 6 → centeredCubeMoment (n+3) (h+d) v -
      centeredCubeMoment (n+3) (h-d) v =
      v*d*((n:ℝ)+1)*((n:ℝ)+2)*((n:ℝ)+3)*uniformCubeMoment n m b) : False := by
  have eqn (n : ℕ) (hn : n ≤ 6) := H n hn
  have H1 := eqn 1 (by decide)
  have H2 := eqn 2 (by decide)
  have H3 := eqn 3 (by decide)
  have H4 := eqn 4 (by decide)
  have H6 := eqn 6 (by decide)
  norm_num [centeredCubeMoment,uniformCubeMoment] at H1 H2 H3 H4 H6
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
  rw [hu] at H4 H6
  have dropPower (n : ℕ) (z : ℝ) (hz : v*d*d^n*z=0) : z=0 :=
    (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hv hd) (pow_ne_zero _ hd))
  have ce : 816*u^2-844*u-1=0 := by
    apply dropPower 4
    rw [hu]
    linear_combination -(50:ℝ)/27 * H4
  have cf : -1-2466*u-23352*u^2+21152*u^3=0 := by
    apply dropPower 6
    rw [hu]
    linear_combination -(25:ℝ)/27 * H6
  have impossible : (1:ℝ)=0 := by
    linear_combination ((272665144*u^2-301217806*u-31440989)/20553750)*ce +
      ((10887239-10518852*u)/20553750)*cf
  norm_num at impossible

end SparseCubes


namespace SparseCubes


theorem uniformCubeMatch_affine (p m₁ m₂ m₃ v₁ v₂ v₃ a b : ℝ)
    (H : ∀ n : ℕ, n ≤ 6 → p*uniformCubeMoment n m₁ v₁ +
       (1-p)*uniformCubeMoment n m₂ v₂ = uniformCubeMoment n m₃ v₃) :
    ∀ n : ℕ, n ≤ 6 → p*uniformCubeMoment n (a*m₁+b) (a^2*v₁) +
       (1-p)*uniformCubeMoment n (a*m₂+b) (a^2*v₂) =
       uniformCubeMoment n (a*m₃+b) (a^2*v₃) := by
  have h1 := H 1 (by decide)
  have h2 := H 2 (by decide)
  have h3 := H 3 (by decide)
  have h4 := H 4 (by decide)
  have h5 := H 5 (by decide)
  have h6 := H 6 (by decide)
  simp [uniformCubeMoment] at h1 h2 h3 h4 h5 h6
  intro n hn
  interval_cases n <;> simp only [uniformCubeMoment]
  · ring
  · linear_combination 1*a^1*b^0*h1
  · linear_combination 2*a^1*b^1*h1 + 1*a^2*b^0*h2
  · linear_combination 3*a^1*b^2*h1 + 3*a^2*b^1*h2 + 1*a^3*b^0*h3
  · linear_combination 4*a^1*b^3*h1 + 6*a^2*b^2*h2 + 4*a^3*b^1*h3 + 1*a^4*b^0*h4
  · linear_combination 5*a^1*b^4*h1 + 10*a^2*b^3*h2 + 10*a^3*b^2*h3 + 5*a^4*b^1*h4 + 1*a^5*b^0*h5
  · linear_combination 6*a^1*b^5*h1 + 15*a^2*b^4*h2 + 20*a^3*b^3*h3 + 15*a^4*b^2*h4 + 6*a^5*b^1*h5 + 1*a^6*b^0*h6

private theorem uniform_normalized_excludes (p v₁ v₂ v₃ : ℝ) (hp : p ≠ 0) (hq : 1-p ≠ 0)
    (H : ∀ n : ℕ, n ≤ 6 → p*uniformCubeMoment n (1-p) v₁ +
       (1-p)*uniformCubeMoment n (-p) v₂ = uniformCubeMoment n 0 v₃) : False := by
  have h2 := H 2 (by decide)
  have h3 := H 3 (by decide)
  have h4 := H 4 (by decide)
  have h5 := H 5 (by decide)
  have h6 := H 6 (by decide)
  norm_num [uniformCubeMoment] at h2 h3 h4 h5 h6
  have cancel {z : ℝ} (e : p*(1-p)*z=0) : z=0 :=
    (mul_eq_zero.mp e).resolve_left (mul_ne_zero hp hq)
  have v1e : v₁=v₂+(2*p-1)/3 := by
    apply sub_eq_zero.mp
    apply cancel
    linear_combination h3/3
  subst v₁
  have v3e : v₃ = v₂ + p*(2*p-1)/3+p*(1-p) := by linear_combination -h2
  subst v₃
  have v2e : v₂=(8*p^2-11*p+8)/9 := by
    apply sub_eq_zero.mp
    apply cancel
    linear_combination (5:ℝ)/4*h4
  subst v₂
  have prodzero : (p-2)*(p+1)*(2*p-1)=0 := by
    apply cancel
    linear_combination (27:ℝ)/4*h5
  rcases mul_eq_zero.mp prodzero with hh | hh
  · rcases mul_eq_zero.mp hh with hh | hh
    · have pp : p=2 := by linarith
      rw [pp] at h6; norm_num at h6
    · have pp : p= -1 := by linarith
      rw [pp] at h6; norm_num at h6
  · have pp : p=1/2 := by linarith
    rw [pp] at h6; norm_num at h6


theorem threeVanish_mixture (p m₁ m₂ m₃ v₁ v₂ v₃ : ℝ) (hp : p ≠ 0) (hq : 1-p ≠ 0)
    (H : ∀ n : ℕ, n ≤ 6 → p*uniformCubeMoment n m₁ v₁ +
       (1-p)*uniformCubeMoment n m₂ v₂ = uniformCubeMoment n m₃ v₃) :
    m₁=m₃ ∧ m₂=m₃ ∧ v₁=v₃ ∧ v₂=v₃ := by
  have h1 := H 1 (by decide)
  simp [uniformCubeMoment] at h1
  by_cases he : m₁=m₂
  · subst m₁
    have hm : m₂=m₃ := by linear_combination h1
    rw [← hm] at H ⊢
    have U := uniformCubeMatch_affine p m₂ m₂ m₂ v₁ v₂ v₃ 1 (-m₂) H
    have h2 := U 2 (by decide)
    have h4 := U 4 (by decide)
    norm_num [uniformCubeMoment] at h2 h4
    have ve : v₃=p*v₁+(1-p)*v₂ := by linear_combination -h2
    subst v₃
    have sq0 : p*(1-p)*(v₁-v₂)^2=0 := by linear_combination (5:ℝ)/13*h4
    have vv : v₁=v₂ := by
      have sq := (mul_eq_zero.mp sq0).resolve_left (mul_ne_zero hp hq)
      nlinarith [sq_nonneg (v₁-v₂)]
    subst v₁
    exact ⟨rfl,rfl,by ring,by ring⟩
  · have hd : m₁-m₂≠0 := sub_ne_zero.mpr he
    let a := (m₁-m₂)⁻¹
    have am₁ : a*m₁ + -(a*m₃) = 1-p := by dsimp [a]; field_simp; linear_combination h1
    have am₂ : a*m₂ + -(a*m₃) = -p := by dsimp [a]; field_simp; linear_combination h1
    have U := uniformCubeMatch_affine p m₁ m₂ m₃ v₁ v₂ v₃ a (-(a*m₃)) H
    simp only [am₁,am₂,add_neg_cancel] at U
    exact (uniform_normalized_excludes p _ _ _ hp hq U).elim

end SparseCubes


namespace SparseCubes

private def sixthObstruction (p z : ℝ) :=
  783*p^2*z^2 - 783*p^2*z + 196*p^2 + 782*p*z^3 - 1956*p*z^2 +
  782*p*z + 196*z^4 - 783*z^3 + 783*z^2

private theorem sixthObstruction_ne (p z : ℝ) (hz : z≠0) (hz' : 1-z≠0) :
    sixthObstruction p z ≠ 0 := by
  intro he
  have hi : 4*(783*z^2-783*z+196)*sixthObstruction p z =
      (2*(783*z^2-783*z+196)*p + 782*z^3-1956*z^2+782*z)^2 +
      2348*z^2*(1-z)^2*(z^2-z+1) := by unfold sixthObstruction; ring
  have hpos : 0 < z^2-z+1 := by nlinarith [sq_nonneg (z-1/2)]
  have hterm : 0 < 2348*z^2*(1-z)^2*(z^2-z+1) := by positivity
  rw [he, mul_zero] at hi
  nlinarith [sq_nonneg (2*(783*z^2-783*z+196)*p + 782*z^3-1956*z^2+782*z)]

set_option maxHeartbeats 8000000 in
private theorem equalMean_normalized_excludes (p z t V : ℝ)
    (hp : p≠0) (hq : 1-p≠0) (hz : z≠0) (hz' : 1-z≠0) (hv : V≠0)
    (H : ∀ n : ℕ, n≤6 → p*centeredCubeMoment n (t+1-z) (V*z/p) +
      (1-p)*centeredCubeMoment n (t-z) (V*(1-z)/(1-p)) = centeredCubeMoment n t V) : False := by
  have zero (n : ℕ) (hn : n≤6) := sub_eq_zero.mpr (H n hn)
  have h4 : p*(1-p)*z*(1-z)+7*V*(z-p)^2=0 := by
    calc
      _ = (p*(1-p)/(3*V)) * (p*centeredCubeMoment 4 (t+1-z) (V*z/p) +
        (1-p)*centeredCubeMoment 4 (t-z) (V*(1-z)/(1-p))-centeredCubeMoment 4 t V) := by
          simp only [centeredCubeMoment]; field_simp; ring
      _ = 0 := by rw [zero 4 (by decide),mul_zero]
  have diff : z-p≠0 := by
    intro he
    rw [he] at h4
    have hnon : p*(1-p)*z*(1-z)≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hp hq) hz) hz'
    exact hnon (by simpa using h4)
  have vval : V= -(p*(1-p)*z*(1-z))/(7*(z-p)^2) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ diff))).2
    linear_combination h4
  have h5 : p*t+14*p*z-7*p-t*z+8*z^2-15*z=0 := by
    calc
      _ = (7*(z-p)/(3*V*z*(1-z))) * (p*centeredCubeMoment 5 (t+1-z) (V*z/p) +
        (1-p)*centeredCubeMoment 5 (t-z) (V*(1-z)/(1-p))-centeredCubeMoment 5 t V) := by
          rw [vval]; simp only [centeredCubeMoment]; field_simp [hp,hq,hz,hz',diff]; ring
      _ = 0 := by rw [zero 5 (by decide),mul_zero]
  have tval : t=(14*p*z-7*p+8*z^2-15*z)/(z-p) := by
    apply (eq_div_iff diff).2
    linear_combination -h5
  apply sixthObstruction_ne p z hz hz'
  calc
    _ = (-49*(z-p)^2/(36*V*z*(1-z))) * (p*centeredCubeMoment 6 (t+1-z) (V*z/p) +
       (1-p)*centeredCubeMoment 6 (t-z) (V*(1-z)/(1-p))-centeredCubeMoment 6 t V) := by
        rw [vval,tval]; simp only [centeredCubeMoment,sixthObstruction]
        field_simp [hp,hq,hz,hz',diff]; ring
    _ = 0 := by rw [zero 6 (by decide),mul_zero]

theorem centeredCubeMoment_scale (n : ℕ) (hn : n≤6) (s v a : ℝ) :
    centeredCubeMoment n (a*s) (a^2*v) = a^n*centeredCubeMoment n s v := by
  interval_cases n <;> simp only [centeredCubeMoment] <;> ring

set_option maxHeartbeats 2000000 in

theorem equalMean_mixture (p s₁ s₂ s₃ v₁ v₂ v₃ : ℝ)
    (hp : p≠0) (hq : 1-p≠0) (hv1 : v₁≠0) (hv2 : v₂≠0) (hv3 : v₃≠0)
    (H : ∀ n : ℕ, n≤6 → p*centeredCubeMoment n s₁ v₁ +
      (1-p)*centeredCubeMoment n s₂ v₂ = centeredCubeMoment n s₃ v₃) :
    s₁=s₃ ∧ s₂=s₃ ∧ v₁=v₃ ∧ v₂=v₃ := by
  have h2 := H 2 (by decide)
  have h3 := H 3 (by decide)
  have h4 := H 4 (by decide)
  simp only [centeredCubeMoment] at h2 h3 h4
  have v3 : v₃=p*v₁+(1-p)*v₂ := by linear_combination -h2/3
  by_cases he : s₁=s₂
  · subst s₁
    have hs : (s₂-s₃)*v₃=0 := by linear_combination h3/3-s₂*h2/3
    have same := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hv3)
    subst s₂
    rw [v3] at h4
    have sv : p*(1-p)*(v₁-v₂)^2=0 := by linear_combination h4/21
    have dif := (mul_eq_zero.mp sv).resolve_left (mul_ne_zero hp hq)
    have vv : v₁=v₂ := by nlinarith [sq_nonneg (v₁-v₂)]
    subst v₁
    have vv3 : v₂=v₃ := by linear_combination -v3
    exact ⟨rfl,rfl,vv3,vv3⟩
  · have hd : s₁-s₂≠0 := sub_ne_zero.mpr he
    let a := (s₁-s₂)⁻¹
    let z := p*v₁/v₃
    let t := a*s₃
    let V := a^2*v₃
    have ha : a≠0 := inv_ne_zero hd
    have hz : z≠0 := div_ne_zero (mul_ne_zero hp hv1) hv3
    have wz : 1-z=(1-p)*v₂/v₃ := by dsimp [z]; field_simp; linear_combination v3
    have hz' : 1-z≠0 := by rw [wz]; exact div_ne_zero (mul_ne_zero hq hv2) hv3
    have hV : V≠0 := mul_ne_zero (pow_ne_zero _ ha) hv3
    have am1 : t+1-z=a*s₁ := by
      dsimp [t,a,z]; field_simp; linear_combination -h3/3 + s₂*h2/3
    have am2 : t-z=a*s₂ := by
      dsimp [t,a,z]; field_simp; linear_combination -h3/3 + s₂*h2/3
    have av1 : V*z/p=a^2*v₁ := by dsimp [V,z]; field_simp
    have av2 : V*(1-z)/(1-p)=a^2*v₂ := by rw [wz]; dsimp [V]; field_simp
    apply (equalMean_normalized_excludes p z t V hp hq hz hz' hV ?_).elim
    intro n hn
    rw [am1, am2, av1, av2]
    change _ = centeredCubeMoment n (a*s₃) (a^2*v₃)
    rw [centeredCubeMoment_scale n hn, centeredCubeMoment_scale n hn, centeredCubeMoment_scale n hn]
    linear_combination a^n * H n hn

end SparseCubes

namespace SparseCubes
open Polynomial
open scoped BigOperators
noncomputable section

def Arm.value (g : Arm) (r : ℝ) : ℝ := g.leftMass r + g.rightMass r
def Arm.Genuine (g : Arm) : Prop := g.A ≠ 0 ∧ g.B ≠ 0 ∧ g.left ≠ g.right

theorem genuine_arm (P : ℝ[X]) (h : P.support.card = 2) :
    ∃ g : Arm, g.poly = P ∧ g.Genuine := by
  obtain ⟨k,l,hkl,hs⟩ := Finset.card_eq_two.mp h
  refine ⟨⟨k,l,P.coeff k,P.coeff l⟩, ?_, ?_⟩
  · simpa [Arm.poly,hs,hkl] using P.as_sum_support_C_mul_X_pow.symm
  · exact ⟨Polynomial.mem_support_iff.mp (by simp [hs]),
      Polynomial.mem_support_iff.mp (by simp [hs]), hkl⟩

theorem Arm.variance_ne (g : Arm) (r : ℝ) (hr : r ≠ 0) (hg : g.Genuine)
    (hval : g.value r ≠ 0) : g.variance r ≠ 0 := by
  have hL : g.leftMass r ≠ 0 := mul_ne_zero hg.1 (pow_ne_zero _ hr)
  have hR : g.rightMass r ≠ 0 := mul_ne_zero hg.2.1 (pow_ne_zero _ hr)
  have hn : (g.left:ℝ) ≠ g.right := by exact_mod_cast hg.2.2
  have hsum : g.leftMass r + g.rightMass r ≠ 0 := hval
  have ha : 1 - g.leftMass r/(g.leftMass r+g.rightMass r) ≠ 0 := by
    rw [← div_self hsum, ← sub_div]
    simpa using div_ne_zero hR hsum
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hL hsum) ha) (pow_ne_zero _ (sub_ne_zero.mpr hn))

def total (s : Fin 3 → ℝ) (g : Fin 3 → Arm) : ℝ[X] :=
    ∑ i, C (s i) * (g i).poly^3

def LowMoments (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ) : Prop :=
    ∀ n < 10, ∀ t : ℝ, (∑ i, s i * moment (3*t) r n ((g i).poly^3)) = 0

theorem low_of_ten (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ)
    (h : 10 ≤ (total s g).rootMultiplicity r) : LowMoments s g r := by
  intro n hn t
  simpa only [total, moment_sum, moment_C_mul] using
    moment_eq_zero_of_lt_rootMultiplicity (3*t) r (total s g) (lt_of_lt_of_le hn h)

theorem low_perm (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ) (h : LowMoments s g r)
    (e : Equiv.Perm (Fin 3)) : LowMoments (s ∘ e) (g ∘ e) r := by
  intro n hn t
  exact (Equiv.sum_comp e (fun i => s i * moment (3*t) r n ((g i).poly^3))).trans (h n hn t)

theorem total_perm (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (e : Equiv.Perm (Fin 3)) :
    total (s ∘ e) (g ∘ e) = total s g :=
  Equiv.sum_comp e (fun i => C (s i) * (g i).poly^3)


theorem normalized_low (s : Fin 3 → ℝ) (g : Fin 3 → Arm) (r : ℝ)
    (hn : ∀ i, (g i).value r ≠ 0) (h : LowMoments s g r) (t : ℝ) (n : ℕ) (hlt : n < 10) :
    (∑ i, (s i * ((g i).value r)^3) *
      Chart.rawMoment ((g i).mean r-t) ((g i).variance r) ((g i).skew r) n) = 0 := by
  convert h n hlt t using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [arm_normalized _ _ _ _ (hn i)]
  simp only [Arm.value, mul_assoc]

theorem centered_raw (s v : ℝ) (n : ℕ) (hn : n ≤ 6) :
    Chart.rawMoment 0 v s n = centeredCubeMoment n s v := by
  interval_cases n <;> norm_num [Chart.rawMoment, centeredCubeMoment] <;> ring

end
end SparseCubes
end PEqualNP.Outside.L_gct_234
