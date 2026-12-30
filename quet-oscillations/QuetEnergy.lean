module

public import QuetPhase

@[expose] public section

/-!
# Mean of the squared lags

Each complete block contributes the sum of the first d−1 squares.
Summing its discrepancy from one third of the change in the squared
argument gives a power saving, even with a final incomplete block.
-/

namespace Quet
open Real Finset
noncomputable section

lemma inc_eq {p j : ℕ} (hp : 1 ≤ p) (hj : j < inc p) : inc (a p+j) = a p := by
  have hh : 1 ≤ a p+j := (hp.trans (increasing.id_le p)).trans (by omega)
  have he := greatest hh
  refine le_antisymm ?_ (he.2 ⟨p,hp,rfl,by omega⟩)
  obtain ⟨q,_,hq,hle⟩ := he.1
  rw [hq]
  apply increasing.monotone
  by_contra! ht
  have hu : a (p+1) ≤ a q := increasing.monotone ht
  rw [step hp] at hu
  omega

lemma lag_block {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ inc p) :
    lagEnergy (a p+j) - lagEnergy (a p) =
      (j:ℝ)*((j:ℝ)-1)*(2*(j:ℝ)-1)/6 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have he : lagEnergy (a p+k+1) = lagEnergy (a p+k) + ((k:ℝ))^2 := by
      have h1 : a p+k-1+1 = a p+k := Nat.sub_add_cancel
        ((hp.trans (increasing.id_le p)).trans (by omega))
      rw [lagEnergy,lagEnergy,Nat.add_sub_cancel]
      conv_lhs => arg 2; rw [← h1]
      rw [partialSum_succ,h1,inc_eq hp hj,Nat.cast_add,add_sub_cancel_left]
    rw [← Nat.add_assoc,he]
    push_cast
    linarith only [ih (by omega)]

def energyError (p : ℕ) := lagEnergy p - (p:ℝ)^2 / 3

lemma lag_jump {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ inc p) :
    energyError (a p+j) - energyError (a p) =
    (j:ℝ)/6 * (2*((j:ℝ)^2-(p:ℝ)^2)+2*deficit p-5*j+1) := by
  rw [energyError,energyError,Nat.cast_add,deficit]
  linarith only [lag_block hp hj]

lemma lag_whole {p : ℕ} (hp : 1 ≤ p) :
    |energyError (a (p+1)) - energyError (a p)| ≤ 6 * (p:ℝ)^2 * √p := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hs : (p:ℝ) ≤ p * √p := le_mul_of_one_le_right (by positivity)
    (Real.one_le_sqrt.mpr hp')
  have hi : (inc p:ℝ) ≤ p := by exact_mod_cast inc_le_self hp
  have hl : (p:ℝ)-inc p ≤ 3*√p := by
    nlinarith [Real.sqrt_nonneg (p:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p),lag_sq hp]
  have hd : (p:ℝ)^2-(inc p:ℝ)^2 ≤ 6*p*√p := by
    have hh := mul_le_mul hl (show (p:ℝ)+inc p ≤ 2*p by linarith)
      (by positivity) (by positivity)
    linarith only [hh]
  rw [step hp,lag_jump hp le_rfl,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (inc p:ℝ)/6)]
  have hz : |2*((inc p:ℝ)^2-(p:ℝ)^2)+2*deficit p-5*inc p+1| ≤ 36*p*√p := by
    rw [abs_le]
    obtain ⟨hl',hu⟩ := deficit_bound hp
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (inc p)]
  exact (mul_le_mul (show (inc p:ℝ)/6 ≤ p/6 by linarith) hz (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

lemma lag_boundary {p : ℕ} (hp : 1 ≤ p) :
    |energyError (a p)| ≤ 7 * (p:ℝ)^3 * √p := by
  induction p,hp using Nat.le_induction with
  | base => norm_num [energyError,lagEnergy,partialSum]
  | succ p hp ih =>
    have hi : √(p:ℝ) ≤ √((p+1:ℕ):ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ p)
    have hh := (abs_sub_abs_le_abs_sub (energyError (a (p+1))) (energyError (a p))).trans
      (lag_whole hp)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
    push_cast
    linarith only [ih,hh,Real.sqrt_nonneg (p:ℝ),
      show 0 ≤ (p:ℝ)*√p by positivity,show 0 ≤ (p:ℝ)^2*√p by positivity]

lemma lag_incomplete {p j : ℕ} (hp : 1 ≤ p) (hj : j ≤ inc p) :
    |energyError (a p+j) - energyError (a p)| ≤ 4*(p:ℝ)^3 := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hj' : (j:ℝ) ≤ p := by exact_mod_cast hj.trans (inc_le_self hp)
  have hs : √(p:ℝ) ≤ p := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]
  have hz : |2*((j:ℝ)^2-(p:ℝ)^2)+2*deficit p-5*j+1| ≤ 24*(p:ℝ)^2 := by
    rw [abs_le]
    obtain ⟨hl,hu⟩ := deficit_bound hp
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [lag_jump hp hj,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/6)]
  exact (mul_le_mul (show (j:ℝ)/6 ≤ p/6 by linarith) hz (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

lemma Block.root_index {n p j : ℕ} (h : Block n p j) : (p:ℝ) ≤ 3*√n := by
  nlinarith [h.index_sq,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),Real.sqrt_nonneg (n:ℝ)]

lemma Block.fourth_index {n p j : ℕ} (h : Block n p j) : √p ≤ 2*fourth n := by
  nlinarith [fourth_sq n,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p),
    fourth_pos n,h.root_index,Real.sqrt_nonneg (n:ℝ)]

theorem lag_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    |lagEnergy n - (n:ℝ)^2/3| ≤ 528 * budget n := by
  obtain ⟨p,j,h⟩ := block_cover hn
  have he := lag_incomplete h.positive h.offset.le
  rw [h.position] at he
  have hb := lag_boundary h.positive
  have hm := le_mul_of_one_le_right (by positivity : 0 ≤ (p:ℝ)^3) (Real.one_le_sqrt.mpr h.one_le)
  have ht : |energyError n| ≤ 11*(p:ℝ)^3*√p := by
    rw [abs_le] at he hb ⊢
    constructor <;> linarith only [he,hb,hm]
  have hu := mul_le_mul (mul_le_mul h.index_sq h.root_index (by positivity) (by positivity))
    h.fourth_index (by positivity) (by positivity)
  change |energyError n| ≤ _
  unfold budget
  linarith only [hu,ht]

end
end Quet
