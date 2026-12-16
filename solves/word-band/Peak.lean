import Weights

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

def budget (i : ℕ) : ℝ :=
  (i+5:ℝ)*(i+4:ℝ)*(i+3:ℝ)*(2/3:ℝ)^i / 16

lemma budget_step (hi : 3 ≤ i) : budget (i+1) ≤ budget i := by
  have h : (3:ℝ) ≤ i := by exact_mod_cast hi
  have e : budget i - budget (i+1) =
      (i+5:ℝ)*(i+4:ℝ)*(i-3:ℝ)*(2/3:ℝ)^i / 48 := by
    unfold budget
    rw [pow_succ]
    push_cast
    ring
  apply sub_nonneg.mp
  rw [e]
  have : (0:ℝ) ≤ i-3 := by linarith
  positivity

lemma budget_bound (i : ℕ) : budget i < 7 := by
  induction i with
  | zero => norm_num [budget]
  | succ i ih =>
    by_cases h : 3 ≤ i
    · exact (budget_step h).trans_lt ih
    push Not at h
    interval_cases i <;> norm_num [budget]

theorem three_slots (hx : High 1 x) :
    (card x+3)*(card x+2)*(card x+1)*x.countPerms < 7*x.prod^2 := by
  by_cases h : card x < 2
  · by_cases g : x = 0
    · subst x;norm_num
    have e := card_pos.mpr g
    obtain ⟨a,rfl⟩ := card_eq_one.mp (show card x=1 by omega)
    have ha := hx a (by simp)
    change (card (a ::ₘ (0:Bag))+3)*(card (a ::ₘ (0:Bag))+2)*(card (a ::ₘ (0:Bag))+1)*
      (a ::ₘ (0:Bag)).countPerms < 7*(a ::ₘ (0:Bag)).prod^2
    rw [words_fresh (notMem_zero _)]
    norm_num
    nlinarith
  let j := card x - 2
  have hj : card x = j+2 := by unfold j;omega
  have pos : 0 < x.prod := prod_pos fun a ha => by have := hx a ha;omega
  have tail := tail_weight hx hj
  have b := mul_lt_mul_of_pos_right (budget_bound j) (show 0 < (x.prod:ℝ)^2 by positivity)
  have g : ((card x:ℝ)+3)*(card x+2:ℝ)*(card x+1:ℝ)*x.countPerms < 7*(x.prod:ℝ)^2 := by
    apply lt_of_le_of_lt _ b
    rw [hj,Nat.cast_add,Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_left tail (by positivity)).trans
    unfold budget
    exact le_of_eq (by ring)
  exact_mod_cast g

#print axioms three_slots
end
end FactorPoset.Filter
