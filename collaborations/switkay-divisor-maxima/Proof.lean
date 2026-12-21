import Comparison

/-!
# Universal maximizers of weighted divisor sums
Sunidhi Ashtekar and Sarvesh Kapre

Formalization developed with OpenAI Codex. Start with the statements of
`Switkay.classification` and `Switkay.two_tests` at the end of this file.
In H s p a the exponent of the prime power is a+1, so that a starts at zero.
-/

/-! ## From global maxima to prime-power inequalities -/
open Real Finset
noncomputable section
namespace Switkay
variable {n m p q a b : ℕ} {s e : ℝ}

def val (s e : ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ n.divisors, (d : ℝ) ^ (-s)) / (n : ℝ) ^ e

def Hit (n : ℕ) (s : ℝ) := ∃ e : ℝ, 0 < e ∧ ∀ m : ℕ, 0 < m → val s e m ≤ val s e n

lemma vp (s e : ℝ) (hn : n ≠ 0) : 0 < val s e n := by
  unfold val
  apply div_pos _ (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _)
  apply sum_pos
  · intro d hd
    exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_mem_divisors hd) _
  · exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩⟩

lemma vmul (s e : ℝ) (h : m.Coprime n) : val s e (m*n) = val s e m * val s e n := by
  unfold val
  rw [h.divisors_mul, sum_map, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_comm]
  congr 1
  change (∑ z ∈ (m.divisors ×ˢ n.divisors).attach, ((z.val.1 * z.val.2 : ℕ) : ℝ) ^ (-s)) = _
  rw [sum_attach _ (fun z : ℕ × ℕ => ((z.1 * z.2 : ℕ) : ℝ) ^ (-s)), sum_product]
  simp_rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), sum_mul, mul_sum]

@[simp] lemma vone (s e : ℝ) : val s e 1 = 1 := by simp [val]

lemma vprod (s e : ℝ) (hn : n ≠ 0) (S : Finset ℕ) (h : n.primeFactors ⊆ S) :
    val s e n = ∏ p ∈ S, val s e (p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization (val s e) (fun _ _ => vmul s e) (vone s e) hn]
  unfold Finsupp.prod
  apply prod_subset h
  intro p _ hp
  have h0 : n.factorization p = 0 := by
    by_contra hh
    exact hp (Finsupp.mem_support_iff.mpr hh)
  simp [h0]

lemma global_iff (s e : ℝ) (hn : n ≠ 0) :
    (∀ m : ℕ, 0 < m → val s e m ≤ val s e n) ↔
    ∀ p : ℕ, p.Prime → ∀ i : ℕ, val s e (p^i) ≤ val s e (p ^ n.factorization p) := by
  constructor
  · intro h p hp i
    let r := n / p ^ n.factorization p
    have hfac : r * p ^ n.factorization p = n :=
      Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization hn).mpr le_rfl)
    have hr : r ≠ 0 := by intro hr; rw [hr,zero_mul] at hfac; exact hn hfac.symm
    have hc (j : ℕ) : r.Coprime (p^j) := hp.coprime_pow_of_not_dvd (Nat.not_dvd_ordCompl hp hn)
    have h' := h (r*p^i) (Nat.mul_pos (Nat.pos_of_ne_zero hr) (pow_pos hp.pos _))
    rw [vmul _ _ (hc i), ← hfac, vmul _ _ (hc _)] at h'
    exact le_of_mul_le_mul_left h' (vp s e hr)
  · intro h m hm
    let S := m.primeFactors ∪ n.primeFactors
    rw [vprod s e hm.ne' S subset_union_left, vprod s e hn S subset_union_right]
    apply prod_le_prod
    · intro p hp
      have pr := (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
      exact (vp s e (pow_ne_zero _ pr.ne_zero)).le
    · intro p hp
      exact h p ((mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors) _

def x (s : ℝ) (p : ℕ) := (p : ℝ)^(-s)
def G (s : ℝ) (p a : ℕ) := ∑ i ∈ range (a+1), x s p ^ i
def H (s : ℝ) (p a : ℕ) := log (G s p (a+1) / G s p a) / log p

lemma pp (hp : p.Prime) : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
lemma xp (s : ℝ) (hp : p.Prime) : 0 < x s p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (pp hp)) _
lemma xl (hs : 0 ≤ s) (hp : p.Prime) : x s p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (pp hp).le (neg_nonpos.mpr hs)
lemma gs (s : ℝ) (p a : ℕ) : G s p (a+1) = G s p a + x s p ^ (a+1) := sum_range_succ _ _
lemma gp' (s : ℝ) (hp : p.Prime) (a : ℕ) : 1 ≤ G s p a := by
  induction a with
  | zero => simp [G]
  | succ i ih => rw [gs]; exact ih.trans (le_add_of_nonneg_right (pow_nonneg (xp s hp).le _))
lemma gpos (s : ℝ) (hp : p.Prime) (a : ℕ) : 0 < G s p a := zero_lt_one.trans_le (gp' s hp a)
lemma ratio (s : ℝ) (hp : p.Prime) (a : ℕ) :
    G s p (a+1) / G s p a = 1 + x s p ^ (a+1) / G s p a := by
  rw [gs, add_div, div_self (gpos s hp a).ne']
lemma Hpos (s : ℝ) (hp : p.Prime) (a : ℕ) : 0 < H s p a := by
  unfold H
  rw [ratio s hp]
  exact div_pos (log_pos (lt_add_of_pos_right _ (div_pos (pow_pos (xp s hp) _) (gpos s hp _))))
    (log_pos (pp hp))
lemma Hanti (hs : 0 ≤ s) (hp : p.Prime) : Antitone (H s p) := by
  apply antitone_nat_of_succ_le
  intro i
  unfold H
  rw [ratio s hp, ratio s hp i]
  apply div_le_div_of_nonneg_right _ (log_pos (pp hp)).le
  have hp' := xp s hp
  have h1 := gpos s hp i
  have h2 := gpos s hp (i+1)
  apply log_le_log (by positivity)
  apply add_le_add_right
  apply div_le_div₀ (by positivity) _ h1
  · rw [gs]; exact le_add_of_nonneg_right (by positivity)
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (xl hs hp)

lemma vpow (s e : ℝ) (hp : p.Prime) (a : ℕ) :
    val s e (p^a) = G s p a / ((p : ℝ)^e)^a := by
  unfold val G x
  rw [Nat.divisors_prime_pow hp, sum_map, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    mul_comm (a : ℝ), Real.rpow_mul_natCast (by positivity)]
  congr 1
  apply sum_congr rfl
  intro i _
  change ((↑(p^i : ℕ)) : ℝ) ^ (-s) = _
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (i : ℝ),
    Real.rpow_mul_natCast (by positivity)]

lemma step (s e : ℝ) (hp : p.Prime) (a : ℕ) :
    log (val s e (p^(a+1))) - log (val s e (p^a)) = (H s p a - e) * log p := by
  have h := zero_lt_one.trans (pp hp)
  have h1 := Real.rpow_pos_of_pos h e
  unfold H
  rw [vpow s e hp, vpow s e hp, log_div (gpos s hp _).ne' (pow_ne_zero _ h1.ne'),
    log_div (gpos s hp _).ne' (pow_ne_zero _ h1.ne'), log_pow, log_pow, log_rpow h,
    log_div (gpos s hp _).ne' (gpos s hp _).ne', sub_mul, div_mul_cancel₀ _ (log_pos (pp hp)).ne']
  push_cast
  ring

def Fits (n : ℕ) (s e : ℝ) := ∀ p : ℕ, p.Prime → ∀ a : ℕ,
  (a < n.factorization p → e ≤ H s p a) ∧ (n.factorization p ≤ a → H s p a ≤ e)

lemma fits_iff (hn : n ≠ 0) (hs : 0 ≤ s) (e : ℝ) :
    (∀ m : ℕ, 0 < m → val s e m ≤ val s e n) ↔ Fits n s e := by
  rw [global_iff s e hn]
  constructor
  · intro h p hp i
    have hv (j : ℕ) := vp s e (pow_ne_zero j hp.ne_zero)
    have lp := log_pos (pp hp)
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n.factorization p ≠ 0 by omega)
      have h0 := h p hp j
      rw [hj] at h0
      have h1 := sub_nonneg.mpr (log_le_log (hv _) h0)
      rw [step s e hp] at h1
      exact (sub_nonneg.mp (nonneg_of_mul_nonneg_left h1 lp)).trans (Hanti hs hp (by omega))
    · intro hi
      have h1 := sub_nonpos.mpr (log_le_log (hv _) (h p hp (n.factorization p+1)))
      rw [step s e hp] at h1
      exact (Hanti hs hp hi).trans (sub_nonpos.mp (nonpos_of_mul_nonpos_left h1 lp))
  · intro h p hp i
    let f := fun j : ℕ => log (val s e (p^j))
    have lp := log_pos (pp hp)
    have left (j : ℕ) (hj : j < n.factorization p) : f j ≤ f (j+1) := by
      apply sub_nonneg.mp
      unfold f
      rw [step s e hp]
      exact mul_nonneg (sub_nonneg.mpr ((h p hp j).1 hj)) lp.le
    have right (j : ℕ) (hj : n.factorization p ≤ j) : f (j+1) ≤ f j := by
      apply sub_nonpos.mp
      unfold f
      rw [step s e hp]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((h p hp j).2 hj)) lp.le
    apply (log_le_log_iff (vp _ _ (pow_ne_zero _ hp.ne_zero)) (vp _ _ (pow_ne_zero _ hp.ne_zero))).mp
    change f i ≤ f (n.factorization p)
    rcases le_total i (n.factorization p) with hi|hi
    · have aux (j : ℕ) (hij : i ≤ j) (hj : j ≤ n.factorization p) : f i ≤ f j := by
        induction j, hij using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ ih => exact (ih (by omega)).trans (left j hj)
      exact aux _ hi le_rfl
    · induction i, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (right j hj).trans ih

def OrderedAt (n : ℕ) (s : ℝ) := ∀ p a q b : ℕ, p.Prime → q.Prime →
  p^(a+1) ∣ n → ¬q^(b+1) ∣ n → H s q b ≤ H s p a

lemma ordered (hn : n ≠ 0) (hs : 0 ≤ s) (h : Hit n s) : OrderedAt n s := by
  obtain ⟨e,_,he⟩ := h
  have he' := (fits_iff hn hs e).mp he
  intro p a q b hp hq ha hb
  rw [hp.pow_dvd_iff_le_factorization hn] at ha
  rw [hq.pow_dvd_iff_le_factorization hn] at hb
  exact ((he' q hq b).2 (by omega)).trans ((he' p hp a).1 ha)

lemma hit_of_ordered (hn : n ≠ 0) (hs : 0 ≤ s) (h : OrderedAt n s) : Hit n s := by
  by_cases h1 : n = 1
  · subst n
    refine ⟨1,one_pos,fun m hm => ?_⟩
    rw [vone]
    unfold val
    rw [Real.rpow_one, div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _ ∈ m.divisors, (1 : ℝ) := by
        apply sum_le_sum
        intro d hd
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast Nat.pos_of_mem_divisors hd) (by linarith)
      _ ≤ m := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.card_divisors_le_self m
  let w := fun p => H s p (n.factorization p - 1)
  obtain ⟨p,hp,hmin⟩ := exists_min_image n.primeFactors w
    (Nat.nonempty_primeFactors.mpr (by omega))
  have pr := Nat.prime_of_mem_primeFactors hp
  refine ⟨w p, Hpos s pr _, (fits_iff hn hs _).mpr ?_⟩
  intro q hq b
  constructor
  · intro hb
    have hmem : q ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization q ≠ 0)
    exact (hmin q hmem).trans (Hanti hs hq (by omega : n.factorization q - 1 ≥ b))
  · intro hb
    have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    exact h p _ q b pr hq ((pr.pow_dvd_iff_le_factorization hn).mpr (by omega))
      (fun h' => by have := (hq.pow_dvd_iff_le_factorization hn).mp h'; omega)

end Switkay
end

/-! ## A missing smaller power forces a violation -/
open Real Finset
noncomputable section
namespace Switkay
variable {n m p q a b : ℕ} {s e : ℝ}

lemma xnat (k : ℕ) (p a : ℕ) :
    x (k : ℝ) p ^ a = (((p:ℝ)^a)^k)⁻¹ := by
  unfold x
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul]

lemma upper (hp : p.Prime) (a k : ℕ) :
    H k p a ≤ 1 / (((p:ℝ)^(a+1))^k * log p) := by
  have h := gpos (k : ℝ) hp a
  have hx := xp k hp
  unfold H
  rw [ratio _ hp, ← div_div, one_div, ← xnat]
  apply div_le_div_of_nonneg_right _ (log_pos (pp hp)).le
  have u := log_le_sub_one_of_pos (show 0 < 1 + x (k:ℝ) p ^ (a+1) / G k p a by positivity)
  rw [add_sub_cancel_left] at u
  exact u.trans (div_le_self (by positivity) (gp' _ hp _))

lemma lower (hp : p.Prime) (a k : ℕ) :
    1 / ((((p:ℝ)^(a+1))^k) * (((a:ℝ)+2)*log p)) ≤ H k p a := by
  have h := gpos (k:ℝ) hp a
  have h' := gpos (k:ℝ) hp (a+1)
  have hx := xp k hp
  have hg : G k p (a+1) ≤ (a:ℝ)+2 := by
    unfold G
    calc
      _ ≤ ∑ _ ∈ range (a+1+1), (1 : ℝ) := by
        apply sum_le_sum
        exact fun i _ => pow_le_one₀ hx.le (xl (by positivity) hp)
      _ = _ := by simp; ring
  unfold H
  rw [← div_div, one_div, ← xnat, ← div_div]
  apply div_le_div_of_nonneg_right _ (log_pos (pp hp)).le
  apply le_trans _ (one_sub_inv_le_log_of_pos (div_pos h' h))
  rw [inv_div, show 1 - G k p a / G k p (a+1) = (G k p (a+1) - G k p a) / G k p (a+1) by rw [sub_div, div_self h'.ne']]
  have he : G k p (a+1) - G k p a = x (k:ℝ) p ^ (a+1) := by rw [gs, add_sub_cancel_left]
  rw [he]
  exact div_le_div_of_nonneg_left (by positivity) h' hg

theorem power_order (hp : p.Prime) (hq : q.Prime)
    (ho : ∀ k : ℕ, H k q b ≤ H k p a) : p^(a+1) ≤ q^(b+1) := by
  by_contra! h
  have P := zero_lt_one.trans (pp hp)
  have Q := zero_lt_one.trans (pp hq)
  have lp := log_pos (pp hp)
  have lq := log_pos (pp hq)
  have hd : (q:ℝ)^(b+1) / (p:ℝ)^(a+1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast h
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < log p / (((b:ℝ)+2)*log q) by positivity) hd
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  have bad := (lower hq b k).trans ((ho k).trans (upper hp a k))
  rw [one_div_le_one_div (by positivity) (by positivity)] at bad
  linarith only [hk,bad]

def Cut (n m : ℕ) : Prop :=
  ∀ p a : ℕ, p.Prime → (p^(a+1) ∣ n ↔ p^(a+1) ≤ m)

theorem cut_of_hits (hn : n ≠ 0) (h : ∀ s : ℝ, 0 ≤ s → Hit n s) :
    ∃ m ≥ 1, Cut n m := by
  classical
  let R := fun d : ℕ => d=1 ∨ ∃ p a : ℕ, p.Prime ∧ d = p^(a+1) ∧ d ∣ n
  let k := Nat.findGreatest R n
  have h1 : R 1 := Or.inl rfl
  have hmax (d : ℕ) (hd : d ≤ n) (hr : R d) : d ≤ k := by
    by_contra! hlt
    exact Nat.findGreatest_is_greatest hlt hd hr
  refine ⟨k, hmax 1 (by omega) h1, ?_⟩
  intro q b hq
  constructor
  · intro hd
    exact hmax _ (Nat.le_of_dvd (by omega) hd) (.inr ⟨q,b,hq,rfl,hd⟩)
  · intro hle
    by_contra hno
    have hspec : R k := Nat.findGreatest_spec (by omega : 1 ≤ n) h1
    rcases hspec with hk|⟨p,a,hp,hk,hd⟩
    · have : 1 < q^(b+1) := one_lt_pow₀ hq.one_lt (by omega)
      omega
    rw [hk] at hd hle
    have h' : p^(a+1) ≤ q^(b+1) := power_order hp hq fun j =>
      ordered hn (by positivity : (0:ℝ) ≤ j) (h j (by positivity)) p a q b hp hq hd hno
    exact hno ((le_antisymm h' hle) ▸ hd)
end Switkay
end

/-! ## Least common multiples -/
open Real Finset
noncomputable section
namespace Switkay
variable {n m p q a b : ℕ} {s e : ℝ}

def block : ℕ → ℕ
  | 0 => 1
  | m+1 => Nat.lcm (block m) (m+1)

lemma block_ne (m : ℕ) : block m ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.lcm_ne_zero ih (Nat.succ_ne_zero m)

theorem block_spec (m d : ℕ) : block m ∣ d ↔ ∀ i : ℕ, 1 ≤ i → i ≤ m → i ∣ d := by
  induction m with
  | zero => simp [block]; intro i hi he; omega
  | succ m ih =>
    rw [block, Nat.lcm_dvd_iff, ih]
    constructor
    · rintro ⟨h,h'⟩ i hi hm
      rcases Nat.eq_or_lt_of_le hm with rfl|hle
      · exact h'
      · exact h i hi (by omega)
    · exact fun h => ⟨fun i hi hj => h i hi (by omega),h _ (by omega) le_rfl⟩

lemma block_cut (m : ℕ) : Cut (block m) m := by
  intro p a hp
  induction m with
  | zero =>
    have h : 1 < p^(a+1) := one_lt_pow₀ hp.one_lt (by omega)
    rw [block, Nat.dvd_one]
    omega
  | succ m ih =>
    have hpos := pow_pos hp.pos (a+1)
    constructor
    · intro hd
      rw [hp.pow_dvd_iff_le_factorization (block_ne _), block,
        Nat.factorization_lcm (block_ne _) (Nat.succ_ne_zero m), Finsupp.sup_apply, le_sup_iff] at hd
      rcases hd with h|h
      · exact Nat.le_succ_of_le (ih.mp ((hp.pow_dvd_iff_le_factorization (block_ne _)).mpr h))
      · exact Nat.le_of_dvd (by omega) ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)).mpr h)
    · exact fun h => (block_spec _ _).mp (dvd_refl (block (m+1))) _ hpos h

lemma cut_eq (h : Cut n m) : n = block m := by
  have equiv (p k : ℕ) (hp : p.Prime) : p^k ∣ n ↔ p^k ∣ block m := by
    cases k with
    | zero => simp
    | succ i => exact (h p i hp).trans (block_cut m p i hp).symm
  exact Nat.dvd_antisymm
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp => (equiv p k hp).mp)
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp => (equiv p k hp).mpr)

end Switkay
end

/-! ## Transferring the endpoint comparison -/
open Real Finset
noncomputable section
namespace Switkay
variable {n m p q a b : ℕ} {s e : ℝ}

def edge (p a : ℕ) := ((a:ℝ)+1) * log p
lemma edge_log (p a : ℕ) : edge p a = log ((p : ℝ)^(a+1)) := by
  rw [log_pow]; simp [edge]
lemma edge_pos (hp : p.Prime) (a : ℕ) : 0 < edge p a :=
  mul_pos (by positivity : 0 < (a:ℝ)+1) (log_pos (pp hp))
lemma width (p a : ℕ) : edge p (a+1) - edge p a = log p := by
  unfold edge; push_cast; ring
lemma inc (hp : p.Prime) (a : ℕ) : edge p a < edge p (a+1) :=
  sub_pos.mp ((width p a).symm ▸ log_pos (pp hp) : 0 < edge p (a+1) - edge p a)

lemma zero_formula (p a : ℕ) :
    H 0 p a = log (((a:ℝ)+2)/((a:ℝ)+1)) / log p := by
  have he (j : ℕ) : G 0 p j = (j:ℝ)+1 := by simp [G,x]
  unfold H
  rw [he,he]
  push_cast
  ring_nf

lemma zero_slope (hp : p.Prime) (a : ℕ) :
    H 0 p a = (log (edge p (a+1)) - log (edge p a)) / (edge p (a+1) - edge p a) := by
  rw [width, zero_formula]
  unfold edge
  have lp := log_pos (pp hp)
  rw [log_mul (by positivity) lp.ne', log_mul (by positivity) lp.ne',
    log_div (by positivity) (by positivity)]
  push_cast
  ring_nf

lemma F_edge (hp : p.Prime) (hs : 0 < s) (a : ℕ) :
    F s (edge p a) = log (G s p a) + log (1-x s p) := by
  have hx : x s p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (pp hp) (by linarith)
  have he : exp (-(s * edge p a)) = x s p ^ (a+1) := by
    rw [edge_log, log_pow]
    unfold x
    rw [Real.rpow_def_of_pos (zero_lt_one.trans (pp hp)), ← Real.exp_nat_mul]
    congr 1
    ring
  unfold F
  rw [he, ← geom_sum_mul_neg, ← log_mul (gpos s hp a).ne' (sub_pos.mpr hx).ne']
  rfl

lemma pos_slope (hp : p.Prime) (hs : 0 < s) (a : ℕ) :
    H s p a = (F s (edge p (a+1)) - F s (edge p a)) / (edge p (a+1) - edge p a) := by
  unfold H
  rw [width, F_edge hp hs, F_edge hp hs, log_div (gpos s hp _).ne' (gpos s hp _).ne']
  ring

theorem transfer (hp : p.Prime) (hq : q.Prime) (hab : p^(a+1) < q^(b+1))
    (h0 : H 0 q b ≤ H 0 p a) (hs : 0 < s) : H s q b ≤ H s p a := by
  have hlt : edge p a < edge q b := by
    rw [edge_log,edge_log]
    have h := zero_lt_one.trans (pp hp)
    exact log_lt_log (by positivity) (by exact_mod_cast hab)
  rw [zero_slope hq, zero_slope hp] at h0
  rw [pos_slope hq hs, pos_slope hp hs]
  exact compare_slopes hs (edge_pos hp a) (inc hp a) hlt (inc hq b) h0

lemma basic_zero (p : ℕ) : H 0 p 0 = log 2 / log p := by rw [zero_formula]; norm_num

lemma compare_zero (hp : p.Prime) (a r : ℕ) {t : ℕ} (ht : 0 < t) :
    (H 0 p a < (r:ℝ)/t ↔ (a+2)^t < (a+1)^t * p^r) ∧
    ((r:ℝ)/t < H 0 p a ↔ (a+1)^t * p^r < (a+2)^t) := by
  let X := ((a:ℝ)+2)/((a:ℝ)+1)
  have hx : 0 < X := by unfold X; positivity
  have hP := zero_lt_one.trans (pp hp)
  have lp := log_pos (pp hp)
  have Y : (0:ℝ) < t := by exact_mod_cast ht
  have left := log_lt_log_iff (pow_pos hx t) (pow_pos hP r)
  have right := log_lt_log_iff (pow_pos hP r) (pow_pos hx t)
  rw [log_pow, log_pow, mul_comm (t:ℝ)] at left right
  rw [zero_formula, div_lt_div_iff₀ lp Y, div_lt_div_iff₀ Y lp, left, right]
  unfold X
  rw [div_pow, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity),
    mul_comm ((p:ℝ)^r)]
  norm_cast

end Switkay
end

/-! ## The two tests and the excluded indices -/
open Real Finset
noncomputable section
namespace Switkay
variable {n m p q a b : ℕ} {s e : ℝ}

theorem endpoints (hn : n ≠ 0) :
    (∀ s : ℝ, 0 ≤ s → Hit n s) ↔ (∃ m ≥ 1, n = block m) ∧ Hit n 0 := by
  constructor
  · intro h
    obtain ⟨m,hm,hc⟩ := cut_of_hits hn h
    exact ⟨⟨m,hm,cut_eq hc⟩,h 0 le_rfl⟩
  · rintro ⟨⟨m,_,rfl⟩,h⟩ s hs
    rcases hs.eq_or_lt with h0|hp
    · exact h0 ▸ h
    apply hit_of_ordered hn hs
    intro p a q b hpr hqr hin hout
    have hlt := lt_of_le_of_lt ((block_cut m p a hpr).mp hin)
      (lt_of_not_ge (mt (block_cut m q b hqr).mpr hout))
    exact transfer hpr hqr hlt (ordered hn le_rfl h p a q b hpr hqr hin hout) hp

lemma reject {lo hi j r t : ℕ} (htab : rejects lo hi p q j r t)
    (hl : lo ≤ m) (hh : m ≤ hi) (h : Hit (block m) 0) : False := by
  unfold rejects at htab
  simp only [decide_eq_true_eq] at htab
  obtain ⟨hp,hq,hj,_,ht,hlp,_,hu,hp',hq'⟩ := htab
  cases j with
  | zero => omega
  | succ b =>
    have hin : p^(0+1) ∣ block m := (block_cut m p 0 hp).mpr (by simpa using hlp.trans hl)
    have hout : ¬q^(b+1) ∣ block m := mt (block_cut m q b hq).mp (not_le.mpr (hh.trans_lt hu))
    have h1 : H 0 p 0 < (r:ℝ)/t := (compare_zero hp 0 r ht).1.mpr (by simpa using hp')
    have h2 := (compare_zero hq b r ht).2.mpr hq'
    exact (not_lt.mpr (ordered (block_ne m) le_rfl h p 0 q b hp hq hin hout)) (h1.trans h2)

lemma tail_reject (hm : 128 ≤ m) (h : Hit (block m) 0) : False := by
  have hlog : 7 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hm
  let j := Nat.log 2 m - 1
  have hj : 6 ≤ j := by unfold j; omega
  have je : Nat.log 2 m = j+1 := by unfold j; omega
  have hlow := Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have hhigh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  rw [je] at hlow hhigh
  obtain ⟨⟨p,hp,hpl,hpu⟩,hg⟩ := tail j hj
  have hin : p^(0+1) ∣ block m := (block_cut m p 0 hp).mpr (by simpa using hpu.trans hlow)
  have hout : ¬2^(j+1+1) ∣ block m := mt (block_cut m 2 (j+1) Nat.prime_two).mp (not_le.mpr hhigh)
  have h1 : H 0 p 0 < ((1:ℕ):ℝ)/j :=
    (compare_zero hp 0 1 (by omega : 0 < j)).1.mpr (by simpa using hpl)
  have h2 : ((1:ℕ):ℝ)/j < H 0 2 (j+1) := by
    apply (compare_zero Nat.prime_two (j+1) 1 (by omega : 0 < j)).2.mpr
    rw [show 1 + 1 / ((j:ℝ)+2) = ((j:ℝ)+1+2) / ((j:ℝ)+1+1) by field_simp; ring,
        div_pow, lt_div_iff₀ (by positivity), mul_comm] at hg
    rw [pow_one]
    exact_mod_cast hg
  exact (not_lt.mpr (ordered (block_ne m) le_rfl h p 0 2 (j+1) hp Nat.prime_two hin hout))
    (h1.trans h2)

def Seven (n : ℕ) : Prop := n ∈ ([1,2,6,12,60,2520,720720] : List ℕ)

theorem only_seven (hm : 1 ≤ m) (h : Hit (block m) 0) : Seven (block m) := by
  obtain ⟨h7,h8,h11,h17,h32,h64⟩ := negative_rows
  have hsmall : m < 128 := lt_of_not_ge (fun hm => tail_reject hm h)
  have hbad {lo hi p q j r t : ℕ} (ha : rejects lo hi p q j r t) : m < lo ∨ hi < m := by
    by_contra! hh
    exact reject ha hh.1 hh.2 h
  have := hbad h7
  have := hbad h8
  have := hbad h11
  have := hbad h17
  have := hbad h32
  have := hbad h64
  have cases' : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 9 ∨ m = 10 ∨ m = 16 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Seven <;> decide +kernel
end Switkay
end

/-! ## Passing certificates and the complete classification -/
open Real Finset
noncomputable section
namespace Switkay
variable {n m p q a b : ℕ} {s e : ℝ}

lemma accept {N P r t : ℕ} (_hm : 1 ≤ m) (htab : accepts m N P r t) :
    Hit (block m) 0 := by
  unfold accepts at htab
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at htab
  obtain ⟨⟨⟨hr,ht,hP,hpr⟩,_⟩,rows⟩ := htab
  have cert (p : ℕ) (hp : p.Prime) (hle : p ≤ P) :
      (∀ a, p^(a+1) ≤ m → (r:ℝ)/t ≤ H 0 p a) ∧
      (∀ a, m < p^(a+1) → H 0 p a ≤ (r:ℝ)/t) := by
    obtain ⟨j,_,hj,hj',hlo,hhi⟩ := (rows p (by omega)).resolve_left (not_not.mpr hp)
    constructor
    · intro a ha
      have haj : a < j := by
        by_contra! hh
        exact hj'.not_ge ((Nat.pow_le_pow_right hp.pos (Nat.succ_le_succ hh)).trans ha)
      cases j with
      | zero => omega
      | succ j =>
        have lo := hlo.resolve_left (by omega)
        exact ((compare_zero hp j r ht).2.mpr lo).le.trans
          (Hanti le_rfl hp (by omega : a ≤ j))
    · intro a ha
      have hja : j ≤ a := by
        by_contra! hh
        exact ha.not_ge ((Nat.pow_le_pow_right hp.pos hh).trans hj)
      exact (Hanti le_rfl hp hja).trans ((compare_zero hp j r ht).1.mpr hhi).le
  refine ⟨(r:ℝ)/t, by positivity, (fits_iff (block_ne _) le_rfl _).mpr ?_⟩
  intro p hp a
  have he := (hp.pow_dvd_iff_le_factorization (n := block m) (k := a+1) (block_ne m)).symm.trans
    (block_cut m p a hp)
  constructor
  · intro hi
    have ha := he.mp hi
    have hle := (Nat.le_self_pow (by omega : a+1 ≠ 0) p).trans ha
    exact (cert p hp (by omega)).1 a ha
  · intro hi
    have ha : m < p^(a+1) := lt_of_not_ge (fun h' => by have := he.mpr h'; omega)
    rcases le_total p P with hle|hle
    · exact (cert p hp hle).2 a ha
    have h0 := (cert P hpr le_rfl).2 0 (by simpa using hP)
    apply (Hanti le_rfl hp (Nat.zero_le a)).trans
    apply le_trans _ h0
    rw [basic_zero,basic_zero]
    exact div_le_div_of_nonneg_left (log_pos (by norm_num : (1:ℝ) < 2)).le
      (log_pos (pp hpr)) (log_le_log (zero_lt_one.trans (pp hpr)) (by exact_mod_cast hle))

lemma pass_one : Hit (block 1) 0 := by
  apply hit_of_ordered (block_ne _) le_rfl
  intro p a _ _ hp _ hi
  have h := (block_cut _ p a hp).mp hi
  exact False.elim ((one_lt_pow₀ hp.one_lt (by omega : a+1 ≠ 0)).not_ge h)

lemma all_seven (h : Seven n) : ∃ m ≥ 1, n = block m ∧ Hit (block m) 0 := by
  obtain ⟨h2,h3,h4,h5,_,h9,_,h16⟩ := positive_rows
  simp only [Seven,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,by decide +kernel,pass_one⟩
  · exact ⟨2,by decide,by decide +kernel,accept (by decide) h2⟩
  · exact ⟨3,by decide,by decide +kernel,accept (by decide) h3⟩
  · exact ⟨4,by decide,by decide +kernel,accept (by decide) h4⟩
  · exact ⟨5,by decide,by decide +kernel,accept (by decide) h5⟩
  · exact ⟨9,by decide,by decide +kernel,accept (by decide) h9⟩
  · exact ⟨16,by decide,by decide +kernel,accept (by decide) h16⟩

/-- Switkay's original condition, with a variable positive penalty exponent. -/
def Universal (n : ℕ) : Prop := ∀ k : ℝ, k ≤ 0 → ∃ e : ℝ, 0 < e ∧ ∀ x : ℕ, 0 < x →
    (∑ d ∈ x.divisors, (d : ℝ)^k) / (x : ℝ)^e ≤
    (∑ d ∈ n.divisors, (d : ℝ)^k) / (n : ℝ)^e

lemma flip_sign : Universal n ↔ ∀ s : ℝ, 0 ≤ s → Hit n s := by
  constructor
  · exact fun h s hs => h (-s) (neg_nonpos.mpr hs)
  · intro h k hk
    simpa only [Hit,val,neg_neg] using h (-k) (neg_nonneg.mpr hk)

/-- Theorem 1, first assertion. The LCM is specified by its universal property. -/
theorem two_tests (hn : 0 < n) : Universal n ↔
    (∃ m : ℕ, 1 ≤ m ∧ ∀ d : ℕ, (n ∣ d ↔ ∀ i : ℕ, 1 ≤ i → i ≤ m → i ∣ d)) ∧
    (∃ e : ℝ, 0 < e ∧ ∀ x : ℕ, 0 < x →
      (x.divisors.card : ℝ) / (x : ℝ)^e ≤ (n.divisors.card : ℝ) / (n : ℝ)^e) := by
  rw [flip_sign, endpoints hn.ne']
  apply and_congr
  · constructor
    · rintro ⟨m,hm,rfl⟩
      exact ⟨m,hm,block_spec m⟩
    · rintro ⟨m,hm,h⟩
      exact ⟨m,hm,Nat.dvd_antisymm ((h _).mpr ((block_spec m _).mp dvd_rfl))
        ((block_spec m _).mpr ((h _).mp dvd_rfl))⟩
  · simp [Hit,val]

/-- Theorem 1, classification. No reference to the internal definitions in the statement. -/
theorem classification (n : ℕ) (hn : 0 < n) :
    (∀ k : ℝ, k ≤ 0 → ∃ e : ℝ, 0 < e ∧ ∀ x : ℕ, 0 < x →
      (∑ d ∈ x.divisors, (d : ℝ)^k) / (x : ℝ)^e ≤
      (∑ d ∈ n.divisors, (d : ℝ)^k) / (n : ℝ)^e) ↔
    n ∈ ([1, 2, 6, 12, 60, 2520, 720720] : List ℕ) := by
  change Universal n ↔ Seven n
  rw [flip_sign, endpoints hn.ne']
  constructor
  · rintro ⟨⟨m,hm,rfl⟩,h⟩
    exact only_seven hm h
  · intro h
    obtain ⟨m,hm,rfl,h0⟩ := all_seven h
    exact ⟨⟨m,hm,rfl⟩,h0⟩

/-- The earlier entry 120 fails, while 2520 passes. -/
theorem gap : ¬ Universal 120 ∧ Universal 2520 := by
  exact ⟨mt (classification 120 (by decide)).mp (by decide),
    (classification 2520 (by decide)).mpr (by decide)⟩

#print axioms gap
#print axioms two_tests
#print axioms classification
end Switkay
end
