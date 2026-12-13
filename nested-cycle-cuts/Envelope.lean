module

public import LowerBound
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! An algebraic envelope for every finite nested rule. -/
namespace NestedCut
noncomputable section

def rootPoly (r : ℝ) := 3*r^3 + 3*r^2 + 3*r - 1

def price (r : ℝ) := (37 - 9*r^2)/48

def G (a b : ℝ) :=
  (9*(2*a+b)^4 + b*(2*a+b)^3 - 3*b^2*(2*a+b)^2 +
   3*b^3*(2*a+b) - 10*b^4) / 4

theorem gain_ident (a b : ℕ) :
    (gain3 a b : ℝ) = G a b - 2*(a:ℝ)*b := by
  unfold gain3 G
  push_cast
  ring

theorem hom (a b t : ℝ) : G (t*a) (t*b) = t^4 * G a b := by
  unfold G; ring

theorem exact_gap (r a b : ℝ) (hr : rootPoly r = 0) :
    16*(3*price r*((2*a+b)^4-b^4) - G a b) =
      2*a * (b-r*(2*a+b))^2 * ((3+9*r^2)*(2*a) + 12*r*(2*a+b)) := by
  unfold price G
  unfold rootPoly at hr
  linear_combination (-2*a*((1+3*r)*(2*a+b)^3 - (3+3*r)*(2*a+b)^2*b +
    6*(2*a+b)*b^2)) * hr

theorem gain_upper (r : ℝ) (hr : rootPoly r = 0) (hr0 : 0 ≤ r) (a b : ℕ) :
    (gain3 a b : ℝ) ≤ 3 * price r * ((2*(a:ℝ)+b)^4-(b:ℝ)^4) := by
  rw [gain_ident]
  have hg := exact_gap r a b hr
  have h : 0 ≤ 16 * (3*price r*((2*(a:ℝ)+b)^4 - (b:ℝ)^4) - G a b) := by
    rw [hg]
    positivity
  linarith only [h, show 0 ≤ 2*(a:ℝ)*b by positivity]

theorem finite_upper (r : ℝ) (hr : rootPoly r = 0) (hr0 : 0 ≤ r) (ls : List ℕ) :
    (evaluate3 ls : ℝ) ≤ 3 * price r * (size ls : ℝ)^4 := by
  induction ls with
  | nil => simp [evaluate3, size]
  | cons a ls ih =>
    rw [evaluate3, size]
    push_cast only [Int.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
    linarith only [gain_upper r hr hr0 a (size ls), ih]

def rates : Set ℝ := {x | ∃ ls : List ℕ, 0 < size ls ∧
    x = (evaluate3 ls:ℝ) / (3 * (size ls:ℝ)^4)}

def bestNested : ℝ := sSup rates

lemma has_rate : rates.Nonempty := by
  exact ⟨_,[1],by decide,rfl⟩

lemma rate_prob (ls : List ℕ) (hn : 0 < size ls) :
    (evaluate3 ls:ℝ) / (3 * (size ls:ℝ)^4) =
      2 * prob (liftRule (build ls) (size ls)) := by
  rw [lift_value _ hn, ← eval_correct, ← directed_twice]
  push_cast
  have h : (size ls:ℝ) ≠ 0 := by positivity
  field_simp

lemma rate_upper : ∀ x ∈ rates, x ≤ 2 * lambda3 := by
  rintro _ ⟨ls, hn, rfl⟩
  rw [rate_prob ls hn]
  exact mul_le_mul_of_nonneg_left (prob_le_lambda3 (lift_borel _ _)) (by norm_num)

lemma nested_le_all : bestNested ≤ 2 * lambda3 := csSup_le has_rate rate_upper

lemma raw_upper (ls : List ℕ) (hn : 0 < size ls) :
    (evaluate3 ls:ℝ) ≤ bestNested * (3 * (size ls:ℝ)^4) := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 3*(size ls:ℝ)^4)).mp
  exact le_csSup ⟨_,rate_upper⟩ (show _ ∈ rates from ⟨ls,hn,rfl⟩)

lemma best_le_price (r : ℝ) (hr : rootPoly r = 0) (hr0 : 0 ≤ r) :
    bestNested ≤ price r := by
  apply csSup_le has_rate
  rintro _ ⟨ls, hn, rfl⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 3*(size ls:ℝ)^4)).mpr
  linarith only [finite_upper r hr hr0 ls]

lemma size_scale (n : ℕ) (ls : List ℕ) :
    size (ls.map (n * ·)) = n * size ls := by
  induction ls with
  | nil => simp [size]
  | cons a ls ih =>
    rw [List.map_cons, size, size, ih]
    ring

lemma gain_scale (n : ℕ) (hn : 0 < n) (a b : ℕ) :
    (n:ℝ)^4 * (gain3 a b:ℝ) ≤ (gain3 (n*a : ℕ) (n*b : ℕ):ℝ) := by
  rw [gain_ident, gain_ident]
  push_cast
  rw [hom]
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₀ (show 2 ≤ 4 by decide))
    (show 0 ≤ 2*(a:ℝ)*b by positivity)
  linarith only [h]

lemma scale_ge (n : ℕ) (hn : 0 < n) (ls : List ℕ) :
    (n:ℝ)^4 * (evaluate3 ls:ℝ) ≤ (evaluate3 (ls.map (n * ·)):ℝ) := by
  induction ls with
  | nil => simp [evaluate3]
  | cons a ls ih =>
    rw [List.map_cons, evaluate3, evaluate3, size_scale]
    push_cast only [Int.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
    rw [mul_add]
    exact add_le_add (gain_scale n hn a _) ih

end
end NestedCut
