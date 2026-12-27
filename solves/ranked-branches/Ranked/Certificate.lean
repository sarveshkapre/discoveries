import Ranked.Cubic

/-!
# A rational certificate for a ranked split

Set z = 5/8 and s = 23/50. The test function is f(x) = x^s Q(x).
For the geometric rank functional the relevant operator is
x f'(x) + (1-z) f(x/(1+x)). We prove that it is at most x^s
on the entire unit interval, with enough slack in f(1) to show
a strict gain. All constants are rational.
-/

noncomputable section
open Real Set
namespace Ranked

def order : ℝ := 23/50
def ratio : ℝ := 5/8

theorem order_pos : 0 < order := by norm_num [order]
theorem ratio_pos : 0 < ratio := by norm_num [ratio]
theorem ratio_lt_one : ratio < 1 := by norm_num [ratio]

def Q (x : ℝ) := 200/167 + x/10 - x^2/64

def slope (x : ℝ) := 1/10 - x/32

def contract (x : ℝ) := x / (1+x)

def test (x : ℝ) := x^order * Q x

/-- x times the derivative. This formula extends to zero. -/
def response (x : ℝ) := x^order * (order * Q x + x * slope x)

theorem test_zero : test 0 = 0 := by simp [test, Real.zero_rpow order_pos.ne']

theorem contract_mem {x : ℝ} (hx : 0 ≤ x) : contract x ∈ Ico (0:ℝ) 1 :=
  ⟨by unfold contract; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem Q_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < Q x := by
  unfold Q
  nlinarith only [hx.1, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

theorem derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt test (response x / x) x := by
  have d := hasDerivAt_id' x
  have q : HasDerivAt Q (slope x) x := by
    convert! ((d.div_const 10).const_add (200/167)).sub
      ((d.pow 2).div_const 64) using 1
    all_goals first | rfl | unfold slope; ring
  have p := d.rpow_const (p := order) (Or.inl hx.ne')
  convert! p.mul q using 1
  rw [response, rpow_sub_one hx.ne']
  field_simp

/-- Bernstein form without binomial normalization. -/
def remainder (x : ℝ) :=
  7711/334000 * x * (1-x)^6 +
  432209/2137600 * x^2 * (1-x)^5 +
  362661233/534400000 * x^3 * (1-x)^4 +
  56356221699/53440000000 * x^4 * (1-x)^3 +
  75006513797/106880000000 * x^5 * (1-x)^2 +
  68470369/534400000 * x^6 * (1-x) +
  2118886801/106880000000 * x^7

theorem remainder_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ remainder x := by
  have a := hx.1
  have b := sub_nonneg.mpr hx.2
  unfold remainder
  positivity

theorem remainder_eq {x : ℝ} (hx : 0 ≤ x) :
    (1+x)^5 * (1 - (order*Q x + x*slope x +
      (1-ratio) * cubic order (contract x) * Q (contract x))) = remainder x := by
  have p : 0 < 1+x := by positivity
  unfold remainder Q slope ratio order cubic contract
  field_simp
  ring

theorem certificate {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    response x + (1-ratio)*test (contract x) ≤ x^order := by
  have a := hx.1
  have p := contract_mem a
  have l := rpow_le_cubic order_pos.le (by norm_num [order]) p.1 p.2
  have g : 0 < 1+x := by positivity
  have h : (contract x)^order = x^order * (1-contract x)^order := by
    have c : 1 - contract x = (1+x)⁻¹ := by unfold contract; field_simp; ring
    rw [c, ← Real.mul_rpow a (by positivity), ← div_eq_mul_inv]
    rfl
  have b := remainder_nonneg hx
  rw [← remainder_eq a] at b
  have m := sub_nonneg.mp (nonneg_of_mul_nonneg_right b (pow_pos g _))
  have upper := mul_le_mul_of_nonneg_left m (rpow_nonneg a order)
  rw [mul_one] at upper
  rw [response, test, h]
  apply le_trans _ upper
  have mul := mul_le_mul_of_nonneg_left l (show 0 ≤ x^order * (1-ratio) * Q (contract x)
    from mul_nonneg (mul_nonneg (rpow_nonneg a _) (sub_nonneg.mpr ratio_lt_one.le))
      (Q_pos ⟨p.1, p.2.le⟩).le)
  linarith only [mul]

theorem margin : 1 + 1/1000 < (1-ratio^2)*(test 1)^2 := by
  norm_num [ratio, test, Q]

end Ranked
