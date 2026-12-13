module

public import Charge

@[expose] public section

namespace Strip
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {u : ℕ → ℤ} {s t n : ℕ} {y : ℤ}

abbrev R : ℚ := 5/3

def pot (u : ℕ → ℤ) (i : ℕ) (y : ℤ) : ℚ :=
  if Up u i then
    let d := y-u i
    if d < -1 then 0 else
    if d = -1 then (if Prev u i then -2 else 0) else
    if d = 0 then (if Hit u i then -3 else 0) - (if Prev u i then 10/3 else 0) else
    if d = 1 then (if Hit u i then -6 else 0) else
    -3*((d:ℚ)+1) + (if Hit u i then 0 else 27/5 * R^d.toNat)
  else 0

lemma step (u : ℕ → ℤ) (i : ℕ) (y : ℤ) :
    (delta u y i:ℚ) + R * pot u i (y-1) ≤ pot u i y := by
  by_cases a : Up u i
  · by_cases hi : 3 ≤ y-u i
    · have h : 2 ≤ y - 1 - u i := by omega
      have e : (y-u i).toNat = (y-1-u i).toNat + 1 := by omega
      have e1 : 0 ≤ 2*(y-u i)-3 := by omega
      have nh : ¬(y - u i = 0 ∧ Hit u i) := by omega
      have nh1 : ¬(y - u i = 1 ∧ Hit u i) := by omega
      have np : ¬(y - u i = -1 ∧ Prev u i) := by omega
      have np1 : ¬(y - u i = 1 ∧ Prev u i) := by omega
      have nh2 : ¬(y - u i = 2 ∧ ¬ Hit u i) := by omega
      simp only [delta,pot,ite_eq_left a,max_eq_right e1, e,pow_succ,ite_eq_right nh,ite_eq_right nh1,
        ite_eq_right nh2,ite_eq_right np,ite_eq_right np1,ite_eq_right (show ¬ y-u i < -1 by omega),
        ite_eq_right (show ¬ y-1-u i < -1 by omega), ite_eq_right (show y-u i ≠ -1 by omega),
        ite_eq_right (show y-1-u i ≠ -1 by omega),ite_eq_right (show y-u i ≠ 0 by omega),
        ite_eq_right (show y-1-u i ≠ 0 by omega),ite_eq_right (show y-u i ≠ 1 by omega),
        ite_eq_right (show y-1-u i ≠ 1 by omega)]
      split <;> push_cast <;> unfold R <;> linarith
    by_cases lo : y-u i < -1
    · have e1 : 2*(y-u i)-3 ≤ 0 := by omega
      simp only [pot,delta,ite_eq_left a,max_eq_left e1,ite_eq_left lo,
        ite_eq_left (show y-1-u i < -1 by omega)]
      have nh : ¬(y - u i = 0 ∧ Hit u i) := by omega
      have nh1 : ¬(y - u i = 1 ∧ Hit u i) := by omega
      have np : ¬(y - u i = -1 ∧ Prev u i) := by omega
      have np1 : ¬(y - u i = 1 ∧ Prev u i) := by omega
      have nh2 : ¬(y - u i = 2 ∧ ¬ Hit u i) := by omega
      simp [nh,nh1,nh2,np,np1]
    have l : y-u i = -1 ∨ y-u i=0 ∨ y-u i=1 ∨ y-u i=2 := by omega
    rw [show y-1=u i+(y-u i)-1 by omega]
    simp only [delta,pot,ite_eq_left a,show u i+(y-u i)-1-u i = (y-u i)-1 by omega]
    rcases l with e|e|e|e <;> by_cases b : Hit u i <;> by_cases c : Prev u i <;>
      norm_num [e,b,c,R,show (2:ℤ).toNat=2 by decide]
  · simp [pot,delta,a]

lemma positive (h : Walk u n) (b : ℤ) (lo : ∀ i < n, b ≤ u i) (j : ℕ) :
    0 ≤ ∑ i ∈ range n, pot u i (b-2+j) := by
  induction j with
  | zero =>
    refine sum_nonneg fun i hi => ?_
    have le := lo i (mem_range.mp hi)
    have e : b-2-u i < -1 := by omega
    simp [pot,e]
  | succ k ih =>
    let y := b-2+((k+1:ℕ):ℤ)
    have hz : y-1 = b-2+k := by unfold y;omega
    have f : (0:ℚ) ≤ (bank u y n : ℚ) := by exact_mod_cast nonneg h le_rfl y
    unfold bank at f
    push_cast at f
    have a := sum_le_sum (s:=range n) (fun i _ => step u i y)
    rw [sum_add_distrib,← mul_sum,hz] at a
    exact le_trans (add_nonneg f (mul_nonneg (by norm_num [R]) ih)) a

end
end Strip
