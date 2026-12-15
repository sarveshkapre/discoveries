import RepeatedCube

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

/-- Number of different words divided by length with the quotient rounded down. -/
def average (t : Bag) : ℕ := t.countPerms / card t

def expected (t : Bag) : ℤ := (-1:ℤ)^(card t-1) * (average t:ℤ)

lemma average_fresh (h : w ∉ x) : average (w ::ₘ x) = x.countPerms := by
  rw [average,words_fresh h,card_cons,Nat.mul_div_cancel_left _ (by omega)]

lemma expected_fresh (h : w ∉ x) :
    expected (w ::ₘ x) = (-1:ℤ)^card x * (x.countPerms:ℤ) := by
  rw [expected,average_fresh h,card_cons,Nat.add_sub_cancel]

lemma equal_words (a : ℕ) (n : ℕ) : (replicate n a).countPerms = 1 := by
  rw [countPerms_filter_ne a,card_replicate,count_replicate_self,Nat.choose_self]
  rw [filter_eq_nil.mpr (by intro b h;exact not_not.mpr (eq_of_mem_replicate h).symm)]
  simp

lemma three_words (p : ℕ) : (p ::ₘ p ::ₘ p ::ₘ (0:Bag)).countPerms = 1 := by
  simpa [replicate_succ] using equal_words p 3

lemma expected_table (hw : 1<w) (hp : p.Prime) :
    value (w ::ₘ w ::ₘ p^3 ::ₘ 0) = expected (w ::ₘ w ::ₘ p^3 ::ₘ 0) ∧
    value (w ::ₘ w ::ₘ p ::ₘ p^2 ::ₘ 0) = expected (w ::ₘ w ::ₘ p ::ₘ p^2 ::ₘ 0) ∧
    value (w ::ₘ w ::ₘ p ::ₘ p ::ₘ p ::ₘ 0) = expected (w ::ₘ w ::ₘ p ::ₘ p ::ₘ p ::ₘ 0) := by
  have n1 : p ≠ p^2 := by rw [sq];exact (grow hp.one_lt hp.one_lt).ne
  have n2 : p^2 ≠ p^3 := by
    rw [pow_succ p 2];exact (grow (one_lt_pow₀ hp.one_lt (by decide : 2≠0)) hp.one_lt).ne
  have n3 : p ≠ p^3 := by
    rw [pow_succ p 2];exact (bigger (one_lt_pow₀ hp.one_lt (by decide : 2≠0)) hp.one_lt).ne
  have pair : (p ::ₘ p^2 ::ₘ (0:Bag)).countPerms = 2 := by
    rw [all_orders (by simp [n1]),card_cons,card_cons,card_zero];decide
  have single (i : ℕ) : ({i}:Bag).countPerms = 1 := by simpa using equal_words i 1
  have two : (p ::ₘ ({p^2}:Bag)).countPerms = 2 := by simpa using pair
  have three : (p ::ₘ p ::ₘ ({p}:Bag)).countPerms = 1 := by simpa using three_words p
  suffices aux : ∀ u v z : ℤ, Table w p u v z →
      (w ≠ p ∨ w=p) → (w ≠ p^2 ∨ w=p^2) → (w ≠ p^3 ∨ w=p^3) →
      ((if w=p^3 then (0:ℤ) else 1) = u) →
      ((if w=p ∨ w=p^2 then (-1:ℤ) else -3) = v) →
      ((if w=p then (0:ℤ) else 2) = z) →
      Table w p (expected (w ::ₘ w ::ₘ p^3 ::ₘ 0))
        (expected (w ::ₘ w ::ₘ p ::ₘ p^2 ::ₘ 0))
        (expected (w ::ₘ w ::ₘ p ::ₘ p ::ₘ p ::ₘ 0)) by
    rcases table_cases hw hp with ⟨e,T⟩|⟨e,T⟩|⟨e,T⟩|⟨e,T⟩
    · exact aux _ _ _ T (.inr e) (.inl (e ▸ n1)) (.inl (e ▸ n3))
        (by simp [e,n3]) (by simp [e]) (by simp [e])
    · exact aux _ _ _ T (.inl (e ▸ n1.symm)) (.inr e) (.inl (e ▸ n2))
        (by simp [e,n2]) (by simp [e]) (by simp [e,n1.symm])
    · exact aux _ _ _ T (.inl (e ▸ n3.symm)) (.inl (e ▸ n2.symm)) (.inr e)
        (by simp [e]) (by simp [e,n3.symm,n2.symm]) (by simp [e,n3.symm])
    · have a : w ≠ p := fun h => e (by rw [h];exact dvd_pow_self _ (by decide : 3≠0))
      have b : w ≠ p^2 := fun h => e (by rw [h];exact pow_dvd_pow p (by decide : 2≤3))
      have c : w ≠ p^3 := fun h => e h.dvd
      exact aux _ _ _ T (.inl a) (.inl b) (.inl c) (by simp [c]) (by simp [a,b]) (by simp [a])
  rintro u v z ⟨A,B,C⟩ ma mb mc rfl rfl rfl
  unfold Table expected average
  rw [A,B,C]
  refine ⟨?_,?_,?_⟩
  · rw [countPerms_filter_ne w]
    simp only [filter_cons,filter_zero]
    rcases mc with m|m <;> norm_num [m,Nat.choose,single]
  · rw [countPerms_filter_ne w]
    simp only [filter_cons,filter_zero]
    rcases ma with a|a <;> rcases mb with b|b <;>
      (simp only [ne_eq,a,b,n1,n1.symm,not_true_eq_false,not_false_eq_true,if_true,if_false]; norm_num [Nat.choose,a,b,n1,n1.symm,single,two])
  · rw [countPerms_filter_ne w]
    simp only [filter_cons,filter_zero]
    rcases ma with a|a <;> (simp only [ne_eq,a,not_true_eq_false,not_false_eq_true,if_true,if_false]; norm_num [Nat.choose,a,three])

#print axioms expected_table
end
end FactorPoset.Filter
