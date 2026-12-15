import MixedResult
import DistinctWord
import Residual
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


lemma abs_answer {P : Prop} (e : value t = answer t P) :
    |value t| = (average t:ℤ) + if P then 1 else 0 := by
  rw [e,answer,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact abs_of_nonneg (by split <;> positivity)

lemma average_head (a : ℕ) (x : Bag) : average (a ::ₘ x) ≤ x.countPerms := by
  have g := Nat.div_le_div_right (c:=card x+1) (insertion a x)
  rw [Nat.mul_div_cancel_left _ (by omega)] at g
  rwa [average,card_cons]

lemma peel_average (hw : 1<w) (ht : High 1 t) (he : t.prod = w^2*d)
    (hm : ∃ a ∈ t, w ∣ a) :
    ∃ x, High 1 x ∧ x.prod = w*d ∧ average t ≤ x.countPerms := by
  obtain ⟨b,hb,a,rfl⟩ := hm
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hb
  have g := average_head (w*a) r
  rw [high_cons] at ht
  rw [prod_cons,sq,mul_assoc,mul_assoc] at he
  have er := Nat.eq_of_mul_eq_mul_left (show 0<w by omega) he
  by_cases ha : a=1
  · rw [ha,one_mul] at er
    exact ⟨r,ht.2,er,g⟩
  have h : 1<a := by
    by_contra! h
    have : a=0 := by omega
    simp [this] at ht
  exact ⟨a ::ₘ r,high_cons.mpr ⟨h,ht.2⟩,by rw [prod_cons,er],g.trans (deletion a r)⟩

lemma normal_fits (hn : 0<card t) (h : Normal t) : Fits t := by
  have c := congrArg abs h
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast] at c
  have e : t.countPerms = card t * (value t).natAbs := by
    apply Nat.cast_injective (R:=ℤ)
    rw [Nat.cast_mul,Int.natCast_natAbs];exact c.symm
  have g : card t * average t = t.countPerms := by
    rw [average,e,Nat.mul_div_cancel_left _ hn]
  apply mul_left_cancel₀ (show (card t:ℤ) ≠ 0 by omega)
  rw [h,expected,mul_left_comm,←Nat.cast_mul,g]

def ConstantPair (t : Bag) : Prop := ∃ a : ℕ, t = a ::ₘ a ::ₘ 0

lemma pair_exact (a : ℕ) : value (a ::ₘ a ::ₘ 0) = answer (a ::ₘ a ::ₘ 0) True := by
  rw [pair_value,answer,average,card_cons,card_cons,card_zero,count_step,count_step,
    countPerms_zero,count_cons_self]
  norm_num

lemma three_fit (w : ℕ) : Fits (w ::ₘ w ::ₘ w ::ₘ 0) := by
  unfold Fits
  rw [triple_zero,expected,average,three_words,card_cons,card_cons,card_cons,card_zero]
  norm_num

lemma fit_other (hw : 1<w) (ht : High 1 t) (he : t.prod = w^2*d)
    (hm : ∃ a ∈ t, w ∣ a) (hd : Squarefree d) (h2 : ¬ConstantPair t) : Fits t := by
  by_cases h : w ∈ t
  · obtain ⟨x,rfl⟩ := exists_cons_of_mem h
    rw [prod_cons,sq,mul_assoc] at he
    have eq := Nat.eq_of_mul_eq_mul_left (show 0<w by omega) he
    by_cases n3 : x = w ::ₘ w ::ₘ 0
    · rw [n3];exact three_fit w
    have n2 : x ≠ w ::ₘ 0 := fun e => h2 ⟨w,by rw [e]⟩
    exact normal_fits (by simp) (squarefree_formula hw (high_cons.mp ht).2 eq hd n2 n3)
  obtain ⟨b,hb,a,rfl⟩ := hm
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hb
  have ha : 1<a := by
    by_contra! g
    interval_cases a
    · have := (high_cons.mp ht).1;simp at this
    · simp at h
  rw [prod_cons,sq,mul_assoc,mul_assoc] at he
  have er : (a ::ₘ r).prod = w*d := by rw [prod_cons];exact Nat.eq_of_mul_eq_mul_left (by omega) he
  have nd := enlarged hw ha er hd
  rw [Fits,expected_fresh (fun hm => nd (dvd_prod hm))]
  exact guarded_value (hw.trans (grow hw ha)) (high_cons.mp ht).2 (.inl nd)

theorem sqfree_linear (hw : 1<w) (ht : High 1 t) (he : t.prod = w^2*d)
    (hm : ∃ a ∈ t, w ∣ a) (hd : Squarefree d) :
    value t = answer t (ConstantPair t) ∧ |value t| < (t.prod:ℤ) := by
  obtain ⟨x,hx,ex,le⟩ := peel_average hw ht he hm
  by_cases h : ConstantPair t
  · rw [answer,if_pos h]
    obtain ⟨a,rfl⟩ := h
    have ha := (high_cons.mp ht).1
    refine ⟨by simpa only [answer,if_true] using pair_exact a,?_⟩
    rw [pair_value,prod_cons,prod_cons,prod_zero,mul_one,abs_neg,abs_one]
    exact_mod_cast ha.trans (grow ha ha)
  have f : value t = answer t (ConstantPair t) := by
    rw [answer,if_neg h,add_zero,←expected]
    exact fit_other hw ht he hm hd h
  refine ⟨f,?_⟩
  rw [abs_answer f,if_neg h,add_zero,he]
  exact_mod_cast le.trans_lt (distinct_word hw hx hd ex)

#print axioms sqfree_linear
end
end FactorPoset.Filter
