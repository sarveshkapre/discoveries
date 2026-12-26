module

public import WeakSection
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace BinaryDilation.UlasZmija61

open Polynomial
open BinaryDilation.Basis
open BinaryDilation.WeakSection
open BinaryDilation.Numerator (takeEven linearPow eval_takeEven eval_linearPow)
local notation "X₀" => (PowerSeries.X : Series)

/-- Candidate integer polynomial, checked in the x-basis below. -/
def seedCoefficients : List ℤ := [
  0,
  -48000,
  67416960,
  -22149591040,
  2932064778240,
  -201398775447552,
  8293650707251200,
  -224551032253317120,
  4258470976139427840,
  -59204126524120760320,
  624236880807308820480,
  -5122550770088017920000,
  33378504145588400947200,
  -175421948241073731010560,
  752722996000325841715200,
  -2661986777394914009284608,
  7813755250201904283648000,
  -19132141712532888543559680,
  39197559158995693443481600,
  -67280559084507470946631680,
  96690103886915871518490624,
  -116031713661535463984332800,
  115688956211852342533816320,
  -95080729599929158037667840,
  63665938313488643936747520,
  -34149392004188236180094976,
  14313405187543544522342400,
  -4514287209718201471467520,
  1007192226424541518233600,
  -141670994486089356410880,
  9444732965739290427392
]

private noncomputable def seed : Poly := asPoly seedCoefficients

def numerator (c : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | j+1 => takeEven (linearPow 1 (c*(j+2)) (numerator c j))

private theorem geometric_split (a : ℕ) : Y^a = expand₂ (Y^a)*(1+X₀)^a := by
  calc
    _ = (expand₂ Y*(1+X₀))^a := congrArg (·^a) Y_split
    _ = _ := by rw [mul_pow, map_pow]

private theorem colored_dilate (c : ℕ) :
    colored c = expand₂ (colored c)*Y^c*(1+X₀)^c := by
  unfold colored
  calc
    B^c*Y^c = (expand₂ (B^c)*Y^c)*Y^c := congrArg (·*Y^c) (color_dilate c)
    _ = (expand₂ (B^c)*Y^c)*(expand₂ (Y^c)*(1+X₀)^c) :=
      congrArg ((expand₂ (B^c)*Y^c)*·) (geometric_split c)
    _ = _ := by rw [map_mul]; ring

theorem numerator_semantics (c j : ℕ) :
    evenPart^[j] (colored c) = colored c*Y^(c*j)*Numerator.eval (numerator c j) := by
  induction j with
  | zero => simp [numerator, Numerator.eval]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, numerator, eval_takeEven, eval_linearPow, map_one, one_mul]
    rw [← evenPart_pull]
    congr 1
    have h :
        colored c * Y^(c*j) =
          expand₂ (colored c * Y^(c*(j+1))) * (1+X₀)^(c*(j+2)) := by
      calc
        colored c * Y^(c*j) = expand₂ (colored c) * Y^(c*(j+1)) * (1+X₀)^c := by
          conv_lhs => rw [colored_dilate c]
          rw [Nat.mul_succ, pow_add]
          ring
        _ = _ := by
          conv_lhs => rw [geometric_split (c*(j+1))]
          rw [show c*(j+2) = c*(j+1)+c by ring, pow_add, map_mul]
          ring
    rw [h, mul_assoc]

def residual : List ℤ :=
  Numerator.plus (numerator 15 2)
    (Numerator.plus (Numerator.scale (-1) (linearPow (-1) 30 [1]))
      (Numerator.scale (-1) (clearAt 30 seedCoefficients)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem residual_check :
    residual.all (· == 0) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem weight_check :
    ∀ j : Fin 31, 2 ≤ j.val → (2 : ℤ)^(7+weight j) ∣ entryAt seedCoefficients j := by
  decide +kernel

private theorem seed_weights : WeakSection.Divisible 7 seed := by
  refine ⟨?_, ?_, ?_⟩
  · rw [seed, coeff_asPoly]
    decide
  · rw [seed, asPoly_one]
    decide
  · intro j hj
    rw [seed, coeff_asPoly]
    change (2 : ℤ)^(7+weight j) ∣ entryAt seedCoefficients j
    by_cases h : j < 31
    · exact weight_check ⟨j,h⟩ hj
    · have hl : seedCoefficients.length ≤ j := by
        have hlen : seedCoefficients.length = 31 := by decide
        omega
      simp [entryAt, List.getElem?_eq_none hl]

private theorem seed_semantics : initialDifference 15 = colored 15 * atY seed := by
  have hz := eval_zero_of_all _ residual_check
  simp only [residual, Numerator.eval_plus, Numerator.eval_scale, eval_linearPow,
    show Numerator.eval [1] = 1 by simp [Numerator.eval], map_neg, map_one, neg_one_mul, mul_one, ← sub_eq_add_neg] at hz
  have hr : Numerator.eval (numerator 15 2) =
      (1-X₀)^30 + Numerator.eval (clearAt 30 seedCoefficients) := by
    linear_combination hz
  have hp : Y^30 * Numerator.eval (clearAt 30 seedCoefficients) = atY seed :=
    clear_sound _ _ (by decide)
  have hu : Y^30 * (1-X₀)^30 = 1 := by rw [← mul_pow,Y_inv,one_pow]
  rw [initialDifference, numerator_semantics, hr, ← hp]
  change colored 15 * Y^30 * ((1-X₀)^30 + Numerator.eval (clearAt 30 seedCoefficients)) -
      colored 15 = colored 15 * (Y^30 * Numerator.eval (clearAt 30 seedCoefficients))
  linear_combination colored 15 * hu

/-- At m = 15 the claimed lower bound is strict at every positive index. -/
theorem stronger_divisibility (n : ℕ) :
    (2 : ℤ)^(7 + padicValNat 2 n) ∣ ccount 15 (4*n) - ccount 15 n := by
  let q := Nat.divMaxPow n 2
  let h := padicValNat 2 n
  have he : (2 : ℕ)^h*q = n := (Nat.mul_comm _ _).trans (Nat.divMaxPow_mul_pow_padicValNat 2 n)
  simpa only [he, h] using coefficients_lifted seed_weights seed_semantics h q

theorem sharpness_fails (n : ℕ) :
    padicValInt 2 (ccount 15 (4*n) - ccount 15 n) ≠ padicValNat 2 n + 6 := by
  have h := (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) _ _).mp (stronger_divisibility n)
  intro hEq
  rcases h with h | h
  · rw [h, padicValInt.zero] at hEq
    omega
  · omega

/-- This is the literal per-parameter infinitude assertion for the 4k+3 case. -/
theorem conjecture_6_1_sharpness_false :
    ¬ ∀ k : ℕ, Set.Infinite
      {n : ℕ | 0 < n ∧ padicValInt 2 (ccount (4*k+3) (4*n) - ccount (4*k+3) n) =
        padicValNat 2 n + 6} := by
  intro h
  have hnonempty := (h 3).nonempty
  obtain ⟨n,hn⟩ := hnonempty
  exact sharpness_fails n hn.2

#print axioms stronger_divisibility
#print axioms conjecture_6_1_sharpness_false

end BinaryDilation.UlasZmija61
