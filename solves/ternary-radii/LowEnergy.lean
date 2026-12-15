import Smaller

/-! Find a rational direction whose quadratic cost is at most the average
over the available dimension. Project off a direction only if it is expensive. -/
namespace Ternary.Quad
open Finset
open scoped Classical
noncomputable section
variable {J K I : Type} [Fintype J] [Fintype K] [Fintype I]

def load (U : I → Point J) (v : Point J) := ∑ i, (stat (U i) v)^2

lemma norm_pos {v : Point J} (pos : ∃ j c, 0 < v j c) : 0 < normSq v := by
  obtain ⟨j,c,h⟩ := pos
  exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
    ⟨j,mem_univ j,sum_pos' (fun _ _ => mul_self_nonneg _) ⟨c,mem_univ c,mul_pos h h⟩⟩

def cut (U : I → Point J) (v : Point J) (i : I) :=
  U i - (stat (U i) v / normSq v) • v

lemma cut_eq (U : I → Point J) {v : Point J} (hv : 0 < normSq v) :
    energy (cut U v) = energy U - load U v / normSq v := by
  unfold energy load
  rw [div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold cut
  rw [normSq_proj]
  rw [←div_eq_mul_inv]
  field_simp
  ring

theorem cheap {K : Type} [Fintype K] (p : Point J) (A : K → Point J) (U : I → Point J) (t : ℕ) (b : ℚ)
    (ht : 0 < t) (hd : Fintype.card J + Fintype.card K + t ≤ (live p).card)
    (hb : energy U ≤ t*b) :
    ∃ v : Point J, Refines v p ∧ (∀ j, ∑ c, v j c = 0) ∧
      (∀ k, stat (A k) v = 0) ∧ (∃ j c, 0 < v j c) ∧ load U v ≤ b * normSq v := by
  obtain ⟨v,hv,hm,ha,hp⟩ := direction p A (by omega)
  by_cases h : load U v ≤ b * normSq v
  · exact ⟨v,hv,hm,ha,hp,h⟩
  have hx := norm_pos hp
  have hl : b < load U v / normSq v := (lt_div_iff₀ hx).mpr (not_le.mp h)
  have he := cut_eq U hx
  cases t with
  | zero => omega
  | succ t =>
    have hc : energy (cut U v) < t*b := by push_cast at hb; linarith
    have ht' : 0 < t := by
      by_contra! hn
      have hz : 0 ≤ energy (cut U v) := sum_nonneg fun _ _ => normSq_nonneg _
      rw [show t = 0 by omega,Nat.cast_zero,zero_mul] at hc
      exact hc.not_ge hz
    let B : Option K → Point J := fun k => Option.elim k v A
    obtain ⟨w,hw,hs,hy,hj,hcost⟩ := cheap p B (cut U v) t b ht'
      (by rw [Fintype.card_option]; omega) hc.le
    have orth : stat v w = 0 := hy none
    refine ⟨w,hw,hs,fun k => hy (some k),hj,?_⟩
    simpa only [load,cut,stat_proj,orth,mul_zero,sub_zero] using hcost
termination_by t

lemma cheap_sign (p : Point J) (A : K → Point J) (U : I → Point J) (t : ℕ) (b : ℚ)
    (ht : 0 < t) (hd : Fintype.card J + Fintype.card K + t ≤ (live p).card)
    (hb : energy U ≤ t*b) (g : Point J → ℚ) (hg : ∀ v, g (-v) = -g v) :
    ∃ v : Point J, Refines v p ∧ (∀ j, ∑ c, v j c = 0) ∧ (∀ k, stat (A k) v = 0) ∧
      (∃ j c, 0 < v j c) ∧ load U v ≤ b * normSq v ∧ 0 ≤ g v := by
  obtain ⟨v,hv,hm,hs,⟨j,c,hj⟩,hc⟩ := cheap p A U t b ht hd hb
  by_cases h : 0 ≤ g v
  · exact ⟨v,hv,hm,hs,⟨j,c,hj⟩,hc,h⟩
  have hn : ∃ a, v j a < 0 := by
    by_contra! hh
    have he := single_le_sum (s := univ) (fun z _ => hh z) (mem_univ c)
    rw [hm] at he
    exact hj.not_ge he
  obtain ⟨a,ha⟩ := hn
  refine ⟨-v,?_,?_,?_,⟨j,a,neg_pos.mpr ha⟩,?_,by rw [hg]; exact neg_nonneg.mpr (not_le.mp h).le⟩
  · intro i z e
    simp [hv i z e]
  · intro i
    simp [sum_neg_distrib,hm]
  · intro k
    simpa [stat,sum_neg_distrib] using congrArg Neg.neg (hs k)
  · simpa [load,normSq,stat,sum_neg_distrib] using hc

#print axioms cheap_sign
end
end Ternary.Quad
