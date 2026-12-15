import Obstruction
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Charge

def volume (x : Bag) : ℝ := (x.map (fun v => (Nat.log 2 v : ℝ) + 1)).prod

lemma positive (x : Bag) : 0 < volume x := by
  induction x using Multiset.induction_on with
  | empty => simp [volume]
  | cons a s ih =>
    rw [volume,map_cons,prod_cons]
    exact mul_pos (by positivity) ih

lemma factor (i : ℕ) (x : Bag) : volume (2^i ::ₘ x) = (i+1:ℝ)*volume x := by
  simp [volume,Nat.log_pow (by decide : 1 < 2)]

lemma in_vol (a b : ℕ) (r : Bag) :
    volume (2^(a+b) ::ₘ crossInput (2^a) (2^b) r) =
      (a+b+1:ℝ)*2*3*(a+2)*(a+3)*(b+1)*volume r := by
  have h : 2*2^a=2^(a+1) := by rw [pow_succ,mul_comm]
  have g : 4*2^a=2^(a+2) := by rw [pow_add,mul_comm];rfl
  unfold crossInput
  rw [h,g,factor,show 2 ::ₘ 4 ::ₘ 2^(a+1) ::ₘ 2^(a+2) ::ₘ 2^b ::ₘ r =
     2^1 ::ₘ 2^2 ::ₘ 2^(a+1) ::ₘ 2^(a+2) ::ₘ 2^b ::ₘ r by rfl]
  rw [factor 1,factor 2,factor,factor,factor];push_cast;ring

lemma out_vol (a b : ℕ) (r : Bag) :
    volume (crossOut (2^(a+b)) (2^a) r) =
      (a+b+2:ℝ)*(a+b+3)*(a+4)*volume r := by
  have h : 2^(a+b)*2=2^(a+b+1) := (pow_succ _ _).symm
  have g : 2^(a+b)*4=2^(a+b+2) := by rw [pow_add 2 (a+b) 2];rfl
  have p : 8*2^a=2^(a+3) := by rw [pow_add,mul_comm];rfl
  unfold crossOut
  rw [h,g,p,factor,factor,factor];push_cast;ring

lemma scalar {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 3 ≤ a+b) (hr : 0 < r) :
    (a+b+2)*(a+b+3)*(a+4)*r /
      ((a+b+1)*2*3*(a+2)*(a+3)*(b+1)*r) ≤
        (1/(a+1) + 1/(b+1))/4 := by
  rw [show 1/(a+1) + 1/(b+1) = (a+b+2)/((a+1)*(b+1)) by field_simp;ring]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ a^2+5*a+4 by positivity)]

def penny (k : ℕ) : ℝ := 1 / (k+1:ℝ)^2

lemma term (a b : ℕ) (h : 3 ≤ a+b) (r : Bag) :
    (volume (crossOut (2^(a+b)) (2^a) r) /
       volume (2^(a+b) ::ₘ crossInput (2^a) (2^b) r))^2 ≤
      (penny a + penny b)/8 := by
  have pos := positive r
  rw [in_vol,out_vol]
  have f := scalar (a:=a) (b:=b) (by positivity) (by positivity) (by exact_mod_cast h) pos
  apply le_trans (pow_le_pow_left₀ (by positivity) f 2)
  unfold penny
  rw [←one_pow 2, ←div_pow, ←div_pow]
  nlinarith [sq_nonneg (1/(a+1:ℝ) - 1/(b+1:ℝ))]

lemma pennies (m : ℕ) : ∑ k ∈ Finset.range m, penny k ≤ 2 := by
  let f (k : ℕ) := -2/(k+1:ℝ)
  calc
    _ ≤ ∑ k ∈ Finset.range m, (f (k+1) - f k) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      unfold f penny
      push_cast
      field_simp
      linarith [show 0 ≤ (k:ℝ) by positivity]
    _ = f m - f 0 := Finset.sum_range_sub f m
    _ ≤ 2 := by
      unfold f;norm_num;linarith [show (-2:ℝ)/(m+1) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)]

#print axioms term
#print axioms pennies
end Charge

end
end FactorPoset.Filter
