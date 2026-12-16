import Many
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Slots
variable {p q : ℕ} {S D E P : Finset ℕ}

open FactorPoset.Filter.Tree
variable {k N : ℕ}


lemma dyadic {m : ℕ} (hm : 6 ≤ m) : 10*m ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m h ih => rw [pow_succ];omega

lemma room {m : ℕ} (hm : 6 ≤ m) :
    (2^(4*m)+3)*(5*m)+(5*m+1) ≤ 2^(5*m) := by
  have u := Nat.mul_le_mul_left (2^(4*m)) (dyadic hm)
  have v : 5 ≤ 2^(4*m) := le_trans (by decide : 5≤2^3)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show 5*m=4*m+m by omega,pow_add]
  nlinarith

lemma primes_dyadic {m : ℕ} (hm : 6 ≤ m) :
    2^(4*m)+3 ≤ Nat.primeCounting (2^(5*m)) := by
  let n : ℕ := 2^(5*m)
  have nn : 1 < n := one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : 5*m≠0)
  have nn' : (1:ℝ) < n := by exact_mod_cast nn
  have h1 := Real.log_pos nn'
  have h2 : Real.log ((n:ℝ)+1) ≤ Real.log 2 + Real.log (n:ℝ) := by
    rw [←Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log (n:ℝ) = ((5*m:ℕ):ℝ) * Real.log 2 := by
    unfold n;rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have h4 : (↑(2^(4*m)+3:ℕ):ℝ) * (↑(5*m:ℕ):ℝ) + ((↑(5*m:ℕ):ℝ)+1) ≤ n := by
    exact_mod_cast room hm
  have q := mul_le_mul_of_nonneg_right h4 (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have res : (↑(2^(4*m)+3:ℕ):ℝ) ≤ (n.primeCounting:ℝ) := by
    apply le_trans _ (Chebyshev.pi_ge n)
    rw [le_div_iff₀ h1]
    rw [h3] at h2 ⊢
    linarith
  exact_mod_cast res

theorem four {m : ℕ} (hm : 6 ≤ m) :
    (2:ℝ)^m / 31104 ≤ (↑((Nat.primeCounting (2^(5*m))).choose 4):ℝ) /
      ((↑(2^(5*m):ℕ):ℝ)^3 * 6^4) := by
  let L := Nat.primeCounting (2^(5*m))
  have a : 2^(4*m) + 3 ≤ L := primes_dyadic hm
  have d : (2^(4*m))^4 ≤ 24 * L.choose 4 := by
    have e := Nat.pow_sub_le_descFactorial L 4
    rw [Nat.descFactorial_eq_factorial_mul_choose] at e
    exact le_trans (Nat.pow_le_pow_left (show 2^(4*m) ≤ L+1-4 by omega) 4) e
  have h : (2:ℝ)^m * ((2:ℝ)^(5*m))^3 ≤ 24 * L.choose 4 := by
    rw [←pow_mul,←pow_add,show m+5*m*3=4*m*4 by omega,pow_mul]
    exact_mod_cast d
  rw [Nat.cast_pow,Nat.cast_ofNat,div_le_div_iff₀ (by norm_num) (by positivity)]
  change (2:ℝ)^m * ((2^(5*m))^3 * 6^4) ≤ (L.choose 4:ℝ)*31104
  linarith

#print axioms primes_dyadic
#print axioms four
end Slots

end
end FactorPoset.Filter
