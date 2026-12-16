import DoubleRule

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

theorem twice (hw : 1 < w) (hr : High 1 r) (hn : w ∉ r) (hp : 0 < card r)
    (hd : Squarefree r.prod) (hc : Covered w r.prod) :
    2 * value (w ::ₘ w ::ₘ r) = (-1:ℤ)^(card r+1) * ((w ::ₘ r).countPerms:ℤ) := by
  have hf := entries hr hd hc hn
  have nd := sf_nodup hr hd
  have g := repeated_rule hw hr hn hd hc
  rw [Finset.sum_congr rfl (fun t ht => split_value hw hr hd hf ht),
    Finset.sum_const,nsmul_eq_mul] at g
  have u := pair_count hw nd hf
  have hww := enlarged hw hw (show (w ::ₘ r).prod = w*r.prod by simp) hd
  rw [guarded_value (hw.trans (grow hw hw)) hr (.inl hww),all_orders nd] at g
  rw [words_fresh hn,all_orders nd]
  have c : (card r:ℤ) * card r - card r = (separated w r).card * (2:ℤ) := by
    have l : card r ≤ card r * card r := Nat.le_mul_of_pos_right _ hp
    have eq := congrArg (Nat.cast : ℕ → ℤ) u.symm
    rw [Nat.cast_sub l] at eq
    push_cast at eq
    exact eq
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hp)
  change card r = k+1 at hk
  rw [hk,Nat.factorial_succ,Nat.add_sub_cancel,pow_succ] at g
  rw [hk] at c
  rw [hk,Nat.factorial_succ,pow_succ,pow_succ]
  push_cast at c g ⊢
  linear_combination 2*g - ((-1:ℤ)^k * k.factorial) * c

lemma triple_zero (w : ℕ) : value (w ::ₘ w ::ₘ w ::ₘ 0) = 0 := by
  let X := one w w 2
  let Y := one w (w*w) 1
  have stepXY : up X Y := (one_inc w w 1).reach
  have hn : ¬up Y X := by intro h; have := up_card h; simp [X,Y,one] at this
  have e : cone X \ cone Y = {X} := by
    ext t
    rw [Finset.mem_sdiff,mem_cone,mem_cone,Finset.mem_singleton]
    constructor
    · rintro ⟨h,g⟩
      rcases one_rem (a:=w) (p:=w) (n:=0) h with e|e|e
      · exact e
      · exact (g (by rw [e])).elim
      · exact (g (by simpa [Y,one] using e)).elim
    · rintro rfl
      exact ⟨.refl,hn⟩
  have u := difference_zero stepXY (by simp [X,one]) (by simp [Y,one])
  rw [e,Finset.sum_singleton] at u
  simpa [X,one,replicate_succ] using u

lemma only_three (hr : High 1 r) (hd : Squarefree r.prod)
    (hc : Covered w r.prod) (hm : w ∈ r) : r = w ::ₘ 0 := by
  obtain ⟨s,rfl⟩ := exists_cons_of_mem hm
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s _ =>
    simp only [high_cons] at hr
    rw [prod_cons,prod_cons] at hd hc
    obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd (ne_of_gt hr.2.1)
    have dp := pa.trans (dvd_mul_right a s.prod)
    have pw := hc p hp (dp.trans (dvd_mul_left _ w))
    exact (hp.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.coprime_of_squarefree_mul hd) pw dp)).elim

#print axioms twice
#print axioms triple_zero
end
end FactorPoset.Filter
