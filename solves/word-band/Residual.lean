import Multiplicity
import Unique

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}


def Normal (s : Bag) : Prop :=
  (card s:ℤ) * value s = (-1:ℤ)^(card s - 1) * (s.countPerms:ℤ)

lemma head_eq (w : ℕ) (x : Bag) :
    (card (w ::ₘ x):ℤ) * (x.countPerms:ℤ) =
      ((w ::ₘ x).countPerms:ℤ) * ((w ::ₘ x).count w:ℤ) := by
  have u := count_head (mem_cons_self w x)
  rw [erase_cons_head] at u
  exact_mod_cast u

lemma normalized {q : ℕ} (pos : 0 < q) (h : (w ::ₘ x).count w = q)
    (eq : (q:ℤ)*value (w ::ₘ x) = (-1:ℤ)^card x * (x.countPerms:ℤ)) :
    Normal (w ::ₘ x) := by
  unfold Normal
  rw [show card (w ::ₘ x) - 1 = card x by simp]
  apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by omega)
  have u := head_eq w x
  rw [h] at u
  linear_combination (card (w ::ₘ x):ℤ) * eq + (-1:ℤ)^card x * u

theorem squarefree_formula (hw : 1 < w) (hx : High 1 x) (he : x.prod = w*d)
    (hd : Squarefree d) (n2 : x ≠ w ::ₘ 0) (n3 : x ≠ w ::ₘ w ::ₘ 0) :
    Normal (w ::ₘ x) := by
  by_cases hm : w ∈ x
  · by_cases hc : Covered w d
    · obtain ⟨r,rfl⟩ := exists_cons_of_mem hm
      rw [prod_cons] at he
      have eq := Nat.eq_of_mul_eq_mul_left (show 0<w by omega) he
      subst d
      have hr := (high_cons.mp hx).2
      have hn : w ∉ r := fun h => n3 (by rw [only_three hr hd hc h])
      have hp := card_pos.mpr (show r ≠ 0 from fun h => n2 (by rw [h]))
      exact normalized (q:=2) (by decide) (by simp [count_eq_zero_of_notMem hn])
        (by rw [card_cons];exact twice hw hr hn hp hd hc)
    unfold Covered at hc
    push Not at hc
    obtain ⟨p,hp,pd,pw⟩ := hc
    obtain ⟨a,r,rfl,pa⟩ := contains_prime hp (show p ∣ x.prod by rw [he];exact dvd_mul_of_dvd_right pd w)
    have ha := only_prime hp hd pw he pa rfl
    have miss : a ∉ w ::ₘ r := fun m => ha (pa.trans (dvd_prod m))
    rw [high_cons] at hx
    rw [cons_swap w]
    apply normalized (q:=1) (by decide) (by rw [count_cons_self,count_eq_zero_of_notMem miss])
    rw [Nat.cast_one,one_mul]
    exact guarded_value hx.1 (high_cons.mpr ⟨hw,hx.2⟩) (.inl fun dv => ha (pa.trans dv))
  · apply normalized (q:=1) (by decide) (by rw [count_cons_self,count_eq_zero_of_notMem hm])
    rw [Nat.cast_one,one_mul]
    exact unique_value hw hx hm he hd

theorem normal_le (h : Normal (w ::ₘ x)) : |value (w ::ₘ x)| ≤ (x.countPerms:ℤ) := by
  have a := congrArg abs h
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast] at a
  have c : (1:ℤ) ≤ (count w (w ::ₘ x):ℤ) := by simp
  apply le_of_mul_le_mul_left _ (show 0 < (card (w ::ₘ x):ℤ) by simp)
  rw [a,head_eq]
  exact le_mul_of_one_le_right (by positivity) c

theorem squarefree_bound (hw : 1 < w) (hx : High 1 x) (he : x.prod = w*d)
    (hd : Squarefree d) : |value (w ::ₘ x)| ≤ (x.prod:ℤ)^2 := by
  by_cases n2 : x = w ::ₘ 0
  · rw [n2,pair_value]
    simp
    nlinarith
  by_cases n3 : x = w ::ₘ w ::ₘ 0
  · rw [n3,triple_zero,abs_zero]; positivity
  have b := normal_le (squarefree_formula hw hx he hd n2 n3)
  exact b.trans (by exact_mod_cast perms_sq hx)

#print axioms squarefree_formula
#print axioms squarefree_bound
end
end FactorPoset.Filter
