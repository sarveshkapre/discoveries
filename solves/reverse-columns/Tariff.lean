import ExchangeSum
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

def peak (x : Bag) := x.toFinset.sup id

lemma le_peak (h : a ∈ x) : a ≤ peak x := Finset.le_sup (f:=id) (mem_toFinset.mpr h)

def ticket (w : ℕ) (x t : Bag) :=
  fare w x t * ((w:ℝ) / peak t)^3 / 2^(card (w ::ₘ x) - card t)

lemma ticket_eq (hw : 1 < w) (ha : 1 < a) (ab : a < b) (lt : Below w x)
    (h : pattern w a b x t) : ticket w x t = fare w x t / b^3 / 8 := by
  obtain ⟨c,d,i,j,r,_,_,_,_,sm,_,hs,rfl⟩ := h
  have m : peak (output w a b i r) = w*b := by
    apply le_antisymm _ (le_peak (by simp [output]))
    apply Finset.sup_le
    intro p hp
    replace hp := mem_toFinset.mp hp
    simp only [output,mem_cons] at hp
    have big := grow hw (show 1<b by omega)
    change p ≤ w*b
    rcases hp with rfl|rfl|rfl|hr
    · exact Nat.mul_le_mul_left w ab.le
    · exact le_rfl
    · omega
    · exact (lt _ (by simp [hs,supply,hr])).le.trans big.le
  have sz : card (w ::ₘ x) - card (output w a b i r) = 3 := by
    simp only [hs,supply,output,card_cons];omega
  rw [ticket,sz,m,Nat.cast_mul]
  have pw : 0 < (w:ℝ) := by exact_mod_cast (show 0<w by omega)
  have pb : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  field_simp;ring

lemma reciprocal (w : ℕ) : ∑ b ∈ Finset.Ico 2 w, 1/(b:ℝ)^2 ≤ 1 := by
  by_cases lt : w < 2
  · rw [Finset.Ico_eq_empty_of_le lt.le,Finset.sum_empty];norm_num
  have aux : ∀ k : ℕ, ∑ b ∈ Finset.Ico 2 (k+2), 1/(b:ℝ)^2 ≤ 1 - 1/(k+1:ℝ) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k.succ+2 = k+2+1 by omega,Finset.sum_Ico_succ_top (by omega)]
      apply (add_le_add_left ih _).trans
      push_cast
      field_simp
      linarith
  obtain ⟨k,rfl⟩ : ∃ k, w = k+2 := ⟨w-2,by omega⟩
  exact (aux k).trans (sub_le_self _ (by positivity))

def isExchange (w : ℕ) (x t : Bag) :=
  ∃ a b : ℕ, 1 < a ∧ a < b ∧ pattern w a b x t

theorem all_exchanges (hw : 1 < w) (hx : High 1 x) (lt : Below w x)
    (T : Finset Bag) (h : ∀ t ∈ T, isExchange w x t) :
    ∑ t ∈ T, ticket w x t ≤ 1/8 := by
  unfold isExchange at h
  choose! A B hAB using h
  have big : ∀ t ∈ T, B t ∈ Finset.Ico 2 w := by
    intro t ht
    obtain ⟨ha,ab,c,d,i,j,r,_,_,_,_,_,_,hs,_⟩ := hAB t ht
    exact Finset.mem_Ico.mpr ⟨by omega,lt _ (by simp [hs,supply])⟩
  rw [←Finset.sum_fiberwise_of_maps_to big]
  apply le_trans _ (div_le_div_of_nonneg_right (reciprocal w) (by norm_num : (0:ℝ) ≤ 8))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro b hb
  have pb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b from lt_of_lt_of_le (by decide) (Finset.mem_Ico.mp hb).1)
  have sub : ∀ t ∈ T.filter (fun t => B t = b), A t ∈ Finset.Ico 2 b := by
    intro t ht
    obtain ⟨u,e⟩ := Finset.mem_filter.mp ht
    rw [←e];exact Finset.mem_Ico.mpr ⟨(hAB t u).1,(hAB t u).2.1⟩
  rw [←Finset.sum_fiberwise_of_maps_to sub]
  calc
    _ ≤ ∑ _a ∈ Finset.Ico 2 b, 1/(b:ℝ)^3/8 := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨la,ab⟩ := Finset.mem_Ico.mp ha
      let S := (T.filter (fun t => B t = b)).filter (fun t => A t = a)
      have hs : ∀ t ∈ S, pattern w a b x t := by
        intro t ht
        obtain ⟨u,e⟩ := Finset.mem_filter.mp ht
        obtain ⟨v,g⟩ := Finset.mem_filter.mp u
        rw [←e,←g];exact (hAB t v).2.2
      rw [Finset.sum_congr (s₂:=S) rfl (fun t ht => ticket_eq hw la ab lt (hs t ht)),
          ←Finset.sum_div,←Finset.sum_div]
      gcongr
      exact fixed hw la ab hx lt S hs
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
      have bound : ((b-2:ℕ):ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 2
      field_simp
      linarith

#print axioms all_exchanges
end Tree

end
end FactorPoset.Filter
