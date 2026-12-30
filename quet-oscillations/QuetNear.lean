module

public import QuetPhase

@[expose] public section

/-!
# Two nearby branches

A distance with a logarithmic weight makes the change in the background
directly summable. We include a small diagonal cost to cover integer rounding.
-/

namespace Quet
open Real Finset
noncomputable section

lemma background_zero : backgroundNum 0 = 0 := by simp [backgroundNum,partialSum,lagEnergy]

namespace Envelope
variable {C : ℝ} (h : Envelope C)
include h

lemma background_step (i : ℕ) :
    |backgroundNum (i+1) - backgroundNum i| ≤
    10*C*((i:ℝ)+1)*scale (i+1) := by
  have ha : lagEnergy (i+1) - lagEnergy i ≤ 8*(i:ℝ) ∧ 0 ≤ lagEnergy (i+1)-lagEnergy i := by
    rcases i with _|i
    · simp [lagEnergy,partialSum]
    have h1 : lagEnergy (i+1+1) = lagEnergy (i+1) + (((i+1:ℕ):ℝ)-inc (i+1))^2 := by
      simp [lagEnergy,partialSum_succ]
    rw [h1,add_sub_cancel_left]
    exact ⟨lag_sq (by omega),sq_nonneg _⟩
  have ht : 1 ≤ C * scale (i+1) :=
    one_le_mul_of_one_le_of_one_le h.one (scale_ge (by omega))
  have hb := mul_le_mul_of_nonneg_left ht (show 0 ≤ (i:ℝ)+1 by positivity)
  have hi := mul_le_mul_of_nonneg_left (h.bound (i+1) (by omega)) (show 0 ≤ (i:ℝ)+1 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity),← abs_mul,abs_of_nonneg
    (show 0 ≤ (i:ℝ)+1 by positivity),← Nat.cast_succ,mul_comm _ (e _),e_mul,Nat.cast_succ] at hi
  rw [backgroundNum,backgroundNum,partialSum_succ]
  rw [abs_le] at hi ⊢
  constructor <;> linarith only [hi,hb,ha,Nat.cast_nonneg (α := ℝ) i]

lemma background_increment {q p : ℕ} (hq : q ≤ p) :
    |backgroundNum p - backgroundNum q| ≤
      10*C*(p:ℝ)*scale p*((p:ℝ)-q) := by
  have hi (i : ℕ) (hip : i < p) :
      |backgroundNum (i+1)-backgroundNum i| ≤ 10*C*p*scale p := by
    have hs := scale_ge (show 1 ≤ i+1 by omega)
    have hc := h.pos
    exact (h.background_step i).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hip : (i:ℝ)+1 ≤ p)
        (by positivity)) (scale_mono (by omega) hip) (by linarith) (by positivity))
  set B := 10*C*p*scale p
  suffices ∀ r : ℕ, q ≤ r → r ≤ p → |backgroundNum r - backgroundNum q| ≤ B*((r:ℝ)-q) from
    this p hq le_rfl
  intro r hr
  induction r,hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    intro h1
    rw [Nat.cast_succ]
    exact (abs_sub_le _ (backgroundNum r) _).trans
      (by linarith only [hi r h1,ih (by omega)])

lemma background_bound (p : ℕ) :
    |backgroundNum p| ≤ 10*C*(p:ℝ)^2*scale p := by
  have hh := h.background_increment (Nat.zero_le p)
  rw [background_zero,sub_zero,Nat.cast_zero,sub_zero] at hh
  linarith only [hh]

lemma background_norm {p : ℕ} (hp : 1 ≤ p) : |background p| ≤ 10*C*scale p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [background,abs_div,abs_of_pos (by positivity : 0 < (p:ℝ)^2),
    div_le_iff₀ (by positivity)]
  linarith only [h.background_bound p]

lemma background_change {p q : ℕ} {t : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hc : (|(p:ℝ)-q|+1)*scale p ≤ t*p) : |background p - background q| ≤ 30*C*t := by
  have hp' : 1 ≤ p := by omega
  have hp : 0 < (p:ℝ) := by exact_mod_cast hp'
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have he : (q:ℝ) ≤ p := by exact_mod_cast hqp
  have hs := scale_ge hp'
  have hn := h.pos
  have hx : ((p:ℝ)-q)*scale p ≤ t*p := by
    rw [abs_of_nonneg (sub_nonneg.mpr he)] at hc
    linarith only [hc,hs]
  have hm := mul_le_mul_of_nonneg_left hx (show 0 ≤ 10*C*p by positivity)
  have hh : |background q| ≤ 10*C*scale p :=
    (h.background_norm hq).trans (mul_le_mul_of_nonneg_left (scale_mono hq hqp) (by positivity))
  have hb : |((p:ℝ)^2 - (q:ℝ)^2)*background q| ≤ 20*C*t*(p:ℝ)^2 := by
    have hg : |(p:ℝ)^2 - (q:ℝ)^2| ≤ 2*p*((p:ℝ)-q) := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_mul]
    exact (mul_le_mul hg hh (abs_nonneg _) (mul_nonneg (by positivity)
      (sub_nonneg.mpr he))).trans (by linarith only [hm])
  have ht := h.background_increment hqp
  have hu : (p:ℝ)^2*(background p-background q) =
      backgroundNum p-backgroundNum q - ((p:ℝ)^2-(q:ℝ)^2)*background q := by
    unfold background
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)^2 by positivity)
  rw [← abs_of_pos (show 0 < (p:ℝ)^2 by positivity),← abs_mul,hu,
    abs_of_pos (show 0 < (p:ℝ)^2 by positivity)]
  rw [abs_le] at hb ht ⊢
  constructor <;> linarith only [hb,ht,hm]

end Envelope

structure Near (t : ℝ) (p q : ℕ) : Prop where
  pos : 0 < t
  lo : 1 ≤ p
  hi : 1 ≤ q
  left : (|(p:ℝ)-q|+1)*scale p ≤ t*p
  right : (|(p:ℝ)-q|+1)*scale q ≤ t*q
  costL : 1 ≤ t*fourth p
  costR : 1 ≤ t*fourth q

namespace Near
variable {p q : ℕ} {t C : ℝ} (h : Near t p q)
include h

lemma symm : Near t q p :=
  ⟨h.pos,h.hi,h.lo,by rw [abs_sub_comm]; exact h.right,by rw [abs_sub_comm]; exact h.left,
    h.costR,h.costL⟩

lemma background_close (hc : Envelope C) : |background p - background q| ≤ 30*C*t := by
  rcases le_total p q with hl|hl
  · rw [abs_sub_comm]
    exact hc.background_change h.lo hl h.symm.left
  exact hc.background_change h.hi hl h.left

lemma ratio (ht : t ≤ 1) : q ≤ 2*p := by
  have hi := (le_mul_of_one_le_right (by positivity : 0 ≤ |(p:ℝ)-q|+1)
    (scale_ge h.lo)).trans (h.left.trans
      (mul_le_of_le_one_left (by positivity) ht))
  exact_mod_cast (show (q:ℝ) ≤ 2*p by linarith only [hi,(abs_le.mp
    (show |(p:ℝ)-q| ≤ (p:ℝ) by linarith)).1])

omit h in
lemma a_distance {r : ℕ} (hp : p ≤ r) (hq : q ≤ r) (hp' : 1 ≤ p) (hq' : 1 ≤ q) :
    |(a p:ℝ)-a q| ≤ r*|(p:ℝ)-q| := by
  suffices ∀ i k : ℕ, 1 ≤ i → i ≤ k → k ≤ r → a k ≤ a i + r*(k-i) by
    rcases le_total p q with he|he
    · have ht := this p q hp' he hq
      have ht' : (a q:ℝ) ≤ a p+(r:ℝ)*((q-p:ℕ):ℝ) := by exact_mod_cast ht
      rw [Nat.cast_sub he] at ht'
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast increasing.monotone he)),
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast he : (p:ℝ) ≤ q))]
      linarith
    have ht := this q p hq' he hp
    have ht' : (a p:ℝ) ≤ a q+(r:ℝ)*((p-q:ℕ):ℝ) := by exact_mod_cast ht
    rw [Nat.cast_sub he] at ht'
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast increasing.monotone he)),
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast he : (q:ℝ) ≤ p))]
    linarith
  intro i k hi hik
  induction k,hik using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro hr
    rw [step (show 1 ≤ k by omega),show k+1-i = k-i+1 by omega,Nat.mul_add,Nat.mul_one]
    have hh := ih (by omega)
    have ht := inc_le_self (show 1 ≤ k by omega)
    omega

lemma child_left {m n j l : ℕ} (ht : t ≤ 1) (hu : Block m p j) (hv : Block n q l) :
    (|(m:ℝ)-n|+1)*scale m ≤ 64*t*m := by
  have hr := h.ratio ht
  have hd := a_distance (show p ≤ 2*p by omega) hr h.lo h.hi
  rw [Nat.cast_mul,Nat.cast_ofNat] at hd
  have he1 : (a p:ℝ)+j = m := by exact_mod_cast hu.position
  have he2 : (a q:ℝ)+l = n := by exact_mod_cast hv.position
  have hh : |(m:ℝ)-n|+1 ≤ 4*(p:ℝ)*(|(p:ℝ)-q|+1) := by
    have hr' : (q:ℝ) ≤ 2*p := by exact_mod_cast hr
    have hn : 0 ≤ (p:ℝ)*|(p:ℝ)-q| := by positivity
    rw [← le_sub_iff_add_le,abs_le]
    rw [abs_le] at hd
    constructor <;> linarith only [hd,he1,he2,hu.one_le,hu.offset_le,hv.offset_le,hr',
      Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) l,hn]
  have hs : 0 ≤ scale m := by linarith [scale_ge hu.n_ge]
  have hi := mul_le_mul hh hu.scale_bound hs (by positivity)
  have hl := mul_le_mul_of_nonneg_left h.left (Nat.cast_nonneg (α := ℝ) p)
  have hb := mul_le_mul_of_nonneg_left hu.index_sq h.pos.le
  linarith only [hi,hl,hb]

lemma child_cost {m j : ℕ} (hu : Block m p j) : 1 ≤ 64*t*fourth m := by
  have hs : fourth p ≤ fourth m :=
    Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hu.p_le_n))
  have hh := h.costL.trans (mul_le_mul_of_nonneg_left hs h.pos.le)
  linarith only [hh]

lemma children {m n j l : ℕ} (ht : t ≤ 1) (hu : Block m p j) (hv : Block n q l) :
    Near (64*t) m n := by
  exact ⟨mul_pos (by norm_num) h.pos,hu.n_ge,hv.n_ge,h.child_left ht hu hv,
    by rw [abs_sub_comm]; exact h.symm.child_left ht hv hu,h.child_cost hu,h.symm.child_cost hv⟩

end Near

end
end Quet
