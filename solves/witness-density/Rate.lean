import Lower
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Strip
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {u : ℕ → ℤ} {s t n : ℕ} {y : ℤ}

def Rates (closed : Bool) (minLength : ℕ → ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (b : ℤ) (u : ℕ → ℤ),
    Walk u n → InBand u n b (k+3) → minLength k < n →
    (closed = true → u 0=u n) → (U u n:ℝ) ≤ C * r^k * E u n}

theorem strip_upper (h : Walk u n) {b : ℤ} {k : ℕ} (band : InBand u n b (k+3)) :
    (U u n:ℝ) ≤ 5*(5/3:ℝ)^k * E u n := by
  have e := upper (k:=k+2) h band
  have a : (U u n:ℚ) ≤ 5*R^k * E u n := by
    rw [pow_add] at e
    unfold R at *
    linarith
  have t := Rat.cast_le (K:=ℝ) |>.mpr a
  push_cast [R] at t
  exact t

lemma attain (k t : ℕ) :
    ∃ (n : ℕ) (u : ℕ → ℤ), t<n ∧ Walk u n ∧ InBand u n (- (k:ℤ)-1) (k+3) ∧
      u 0=u n ∧ 0 < (U u n : ℝ) ∧
      (5:ℝ)^k*E u n ≤ 2*3^k*U u n := by
  obtain ⟨n,u,lt,h,band,a,b,le⟩ := Build.realize k 1 t
  obtain ⟨c,_,z⟩ := parts h
  refine ⟨n,u,lt,h,band,a.trans b.symm,?_,?_⟩
  · exact_mod_cast (show 0 < U u n by omega)
  · norm_num only [one_mul, Nat.reduceAdd] at le
    exact_mod_cast le

theorem sharp (closed : Bool) (t : ℕ → ℕ) : IsLeast (Rates closed t) (5/3:ℝ) := by
  constructor
  · exact ⟨by norm_num,5,by norm_num,fun _ _ _ _ h band _ _ => strip_upper h band⟩
  rintro r ⟨_,C,hC,good⟩
  by_contra! less
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/(2*C) by positivity)
    (show (3:ℝ)*r/5 < 1 by linarith)
  rw [div_pow,mul_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  obtain ⟨n,u,lt,h,band,eq,up,le⟩ := attain k (t k)
  have a := good k n _ u h band lt (fun _ => eq)
  have e : (0:ℝ) < E u n := by
    by_contra! ne
    have z := le_antisymm ne (Nat.cast_nonneg _)
    rw [z,mul_zero] at a
    exact up.not_ge a
  have strict := mul_lt_mul_of_pos_right hk e
  have f := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2*3^k by positivity)
  linarith
end
end Strip
#print axioms Strip.strip_upper
#print axioms Strip.sharp
