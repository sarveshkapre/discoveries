module

public import QuetNear

@[expose] public section

/-!
# Alternating descendants

The first descendant of q and the middle descendant of p reverse the sign
of the old error difference and add a quarter. Interchanging roles each
time turns this local difference into a growing one.
-/

namespace Quet
open Real Filter Topology
noncomputable section

lemma midpoint {p : ℕ} (hp : 1 ≤ p) :
    phase (((p/2:ℕ):ℝ)/p) ≤ -(1/4) + 1/(p:ℝ) := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have ha : 2*((p/2:ℕ):ℝ) ≤ p := by exact_mod_cast (show 2*(p/2) ≤ p by omega)
  have hb : (p:ℝ) ≤ 2*((p/2:ℕ):ℝ)+1 := by exact_mod_cast (show p ≤ 2*(p/2)+1 by omega)
  have hc : (0:ℝ) < p := by linarith
  unfold phase
  field_simp
  nlinarith [mul_nonneg (by linarith : 0 ≤ (p:ℝ)-2*((p/2:ℕ):ℝ))
    (by linarith : 0 ≤ 2*((p/2:ℕ):ℝ)+1-p)]

def toll (C : ℝ) := 8001+246*C
def cost (k : ℕ) : ℝ := 1/64^k

lemma cost_pos (k : ℕ) : 0 < cost k := by unfold cost; positivity
lemma cost_small (k : ℕ) : cost k ≤ 1 := by
  rw [cost,div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ (by norm_num)

lemma cost_succ (k : ℕ) : 64*cost (k+1) = cost k := by
  rw [cost,cost,pow_succ]; field_simp

namespace Near

variable {p q : ℕ} {C t : ℝ} (h : Near t p q)
include h

lemma small_defect {n j : ℕ} (he : Envelope C) (hb : Block n p j) :
    |defect n p j| ≤ (4000+108*C)*t := by
  have hv : 0 < fourth p := by linarith [fourth_ge hb.one_le]
  have hc := he.pos
  refine (hb.defect_bound he).trans ((div_le_iff₀ hv).mpr ?_)
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) h.costL

lemma gain (he : Envelope C) :
    e p - e q + 1/4 - toll C*t ≤ e (a q) - e (a p + p/2) := by
  have hh := h.small_defect he (middle_block h.lo)
  have hf := h.symm.small_defect he (first_block h.hi)
  have hw := h.background_close he
  have hm := midpoint h.lo
  have hi : 1/(p:ℝ) ≤ t := by
    have hp : (0:ℝ) < p := by exact_mod_cast h.lo
    rw [div_le_iff₀ hp]
    exact (one_le_mul_of_one_le_of_one_le
      (by linarith [abs_nonneg ((p:ℝ)-q)]) (scale_ge h.lo)).trans h.left
  rw [defect,abs_le] at hh hf
  have hz : phase (((0:ℕ):ℝ)/q) = 0 := by simp [phase]
  rw [abs_le] at hw
  unfold toll
  linarith only [hh,hf,hw,hm,hi,hz]

end Near

theorem paired {C : ℝ} (he : Envelope C) (k : ℕ) {p q : ℕ}
    (h : Near (cost k) p q) {U : ℝ} (hp : scale p ≤ U) (hq : scale q ≤ U) :
    ∃ n m : ℕ, min p q ≤ n ∧ min p q ≤ m ∧ scale n ≤ 2^k*U ∧ scale m ≤ 2^k*U ∧
      e p - e q + k/4 - toll C*(1-cost k) ≤ e n - e m := by
  induction k generalizing p q U with
  | zero => exact ⟨p,q,min_le_left _ _,min_le_right _ _,by simpa,by simpa, by simp [cost]⟩
  | succ k ih =>
    have hb := first_block h.hi
    have hc := middle_block h.lo
    have hi := (h.children (cost_small _) hc hb).symm
    rw [cost_succ] at hi
    obtain ⟨n,m,hn,hm,hl,hr,hd⟩ := ih hi (U := 2*U) (by linarith [hb.scale_bound])
      (by linarith [hc.scale_bound])
    have hv : min p q ≤ min (a q) (a p + p/2) := le_min
      ((min_le_right p q).trans hb.p_le_n) ((min_le_left p q).trans hc.p_le_n)
    refine ⟨n,m,hv.trans hn,hv.trans hm,by rw [pow_succ]; linarith only [hl],
      by rw [pow_succ]; linarith only [hr],?_⟩
    have ht : 0 < toll C := by unfold toll; linarith [he.pos]
    have hu := congrArg (fun t => toll C*t) (cost_succ k)
    rw [Nat.cast_succ]
    linarith only [hd,h.gain he,hu,mul_pos ht (cost_pos (k+1))]

def seed (k : ℕ) : ℕ := ((64:ℕ)^k)^4

lemma seed_large (k : ℕ) : k < seed k := by
  have h : 2^k ≤ (64:ℕ)^k := Nat.pow_le_pow_left (by omega) k
  exact (Nat.lt_two_pow_self (n := k)).trans_le (h.trans (by
    unfold seed
    exact Nat.le_self_pow (by norm_num) _))

lemma seed_scale {k : ℕ} (hk : 1 ≤ k) : scale (seed k) ≤ 25*k := by
  rw [scale,seed]
  push_cast
  rw [Real.log_pow,Real.log_pow,show (64:ℝ)=2^6 by norm_num,Real.log_pow]
  push_cast
  have hh := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)) (Nat.cast_nonneg (α := ℝ) k)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hh,hk']

lemma near_seed {k : ℕ} (hk : 1 ≤ k) : Near (cost k) (seed k) (seed k) := by
  have h1 : 1 ≤ seed k := hk.trans (seed_large k).le
  have hs : (1:ℝ) ≤ seed k := by exact_mod_cast h1
  have ht : (2:ℝ) ≤ 64^k := by
    have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 64 by norm_num) hk
    linarith
  have he : fourth (seed k) = (64:ℝ)^k := by
    rw [fourth,seed]
    push_cast
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sqrt_sq (by positivity),
      Real.sqrt_sq (by positivity)]
  have h2 : 1 ≤ cost k * fourth (seed k) := by
    rw [cost,he,div_mul_cancel₀ _ (by positivity)]
  have h3 : scale (seed k) ≤ cost k * seed k := by
    refine (scale_small hs).trans ?_
    rw [he,cost,seed]
    push_cast
    field_simp
    nlinarith
  exact ⟨cost_pos k,h1,h1,by simpa using h3,by simpa using h3,h2,h2⟩

/-- For each depth, both points fit below log n ≤ 25 k 2^k.
A single constant suffices for every depth. -/
theorem opposite_excursions :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k → ∃ n m : ℕ,
      k ≤ n ∧ k ≤ m ∧ scale n ≤ 2^k*(25*k) ∧ scale m ≤ 2^k*(25*k) ∧
      (k:ℝ)/4 - D ≤ e n - e m := by
  obtain ⟨C,h⟩ := envelope_exists
  have ht : 0 < toll C := by unfold toll; linarith [h.pos]
  refine ⟨toll C,ht,?_⟩
  intro k hk
  obtain ⟨n,m,hn,hm,hl,hr,hd⟩ := paired h k (near_seed hk) (seed_scale hk) (seed_scale hk)
  rw [min_self] at hn hm
  refine ⟨n,m,(seed_large k).le.trans hn,(seed_large k).le.trans hm,hl,hr,?_⟩
  linarith only [hd,mul_pos ht (cost_pos k)]

lemma scale_to_loglog {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (h : scale n ≤ 2^k*(25*k)) :
    log (log (n:ℝ)) ≤ 7*k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0:ℝ) < k := by linarith
  unfold scale at h
  have ht := Real.log_le_log (Real.log_pos (by linarith : (1:ℝ)<n))
    (by linarith only [h] : log (n:ℝ) ≤ (2:ℝ)^k*(25*k))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) hk0.ne'] at ht
  have hi := Real.log_le_log (by norm_num : (0:ℝ)<25) (by norm_num : (25:ℝ) ≤ 2^5)
  rw [Real.log_pow] at hi
  push_cast at hi ht
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  linarith only [ht,hi,h2,hk',mul_le_mul_of_nonneg_left h2 hk0.le,
    Real.log_le_sub_one_of_pos hk0]

/-- Matching order at arbitrarily large arguments. -/
theorem sharp_lower (N : ℕ) : ∃ n : ℕ, N ≤ n ∧
    (n:ℝ)*log (log n)/112 ≤ |remainder n| := by
  obtain ⟨D,_,hd⟩ := opposite_excursions
  obtain ⟨r,hr⟩ := exists_nat_gt (8*D)
  let k := r + N + 2
  have hk : 2 ≤ k := by unfold k; omega
  have hD : 8*D ≤ k := hr.le.trans (by exact_mod_cast (show r ≤ k by unfold k; omega))
  obtain ⟨p,q,hp,hq,hs,ht,he⟩ := hd k (by omega)
  have hh : ∃ n : ℕ, k ≤ n ∧ scale n ≤ 2^k*(25*k) ∧ (k:ℝ)/16 ≤ |e n| := by
    by_cases h : (k:ℝ)/16 ≤ |e p|
    · exact ⟨p,hp,hs,h⟩
    exact ⟨q,hq,ht,by linarith only [h,he,hD,le_abs_self (e p),neg_le_abs (e q)]⟩
  obtain ⟨n,hn,hl,hu⟩ := hh
  have hi := scale_to_loglog (by omega : 1 ≤ k) (by omega : 2 ≤ n) hl
  refine ⟨n,by unfold k at hn; omega,?_⟩
  rw [← e_mul,abs_mul,Nat.abs_cast]
  have hz : log (log (n:ℝ))/112 ≤ |e n| := by linarith only [hi,hu]
  linarith only [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) n)]

end
end Quet
