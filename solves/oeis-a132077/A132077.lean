import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

/-! # The number of decimal digits used versus the number of divisors

A132077 and Greathouse's asymptotic prediction. We isolate the classical
prime number theorem as the sole analytic input external to mathlib.
-/

namespace DecimalDivisors

open Filter Finset
open scoped Topology

def digits (m : ℕ) := (Nat.digits 10 m).toFinset

/-- A132077 starts at 1. The sentinel zero is excluded. -/
def qualifies (m : ℕ) : Prop := 0 < m ∧ (digits m).card = m.divisors.card

instance : DecidablePred qualifies := fun m => by unfold qualifies; infer_instance

def hits (n : ℕ) := (range (n+1)).filter qualifies

def row (n p : ℕ) : Finset ℕ :=
  (n / p^4).primesLE.image fun q => p^4*q

/-- Include the diagonal in the main sum, then pay for the fifth powers. -/
def pool (n : ℕ) := n.primesLE.biUnion (row n)

private lemma split_count {p a : ℕ} (hp : Nat.Prime p) (ha : ¬p ∣ a) (k : ℕ) :
    (p^k*a).divisors.card = (k+1)*a.divisors.card := by
  rw [((hp.coprime_iff_not_dvd.mpr ha).pow_left k).card_divisors_mul,
    Nat.divisors_prime_pow hp, card_map, card_range]

private lemma prime_count {d : ℕ} (hd : d.Prime) (m : ℕ) (hm : m.divisors.card = d) :
    ∃ p : ℕ, p.Prime ∧ m = p^(d-1) := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at hm; have := hd.two_le; omega
  | one => have := hd.two_le; simp at hm; omega
  | prime_pow_mul a p k hp ha hk _ =>
    rw [split_count hp ha] at hm
    have e : k+1 = d := (hd.eq_one_or_self_of_dvd _ (dvd_of_mul_right_eq _ hm)).resolve_left
      (by omega)
    have t : a.divisors.card = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hd.pos
      rw [← e, hm, mul_one, e]
    rw [(Nat.divisors_card_eq_one_iff a).mp t, mul_one, ← e, Nat.add_sub_cancel]
    exact ⟨p,hp,rfl⟩

private theorem ten (m : ℕ) (hm : m.divisors.card = 10) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p^4*q) ∨ ∃ p : ℕ, m = p^9 := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at hm
  | one => simp at hm
  | prime_pow_mul a p k hp ha hk _ =>
    rw [split_count hp ha] at hm
    have dv : k+1 ∣ 10 := dvd_of_mul_right_eq _ hm
    have le := Nat.le_of_dvd (by decide : 0 < 10) dv
    have opts : k = 1 ∨ k = 4 ∨ k = 9 := by
      have h : k ≤ 9 := by omega
      interval_cases k <;> first | decide | exact absurd dv (by decide)
    rcases opts with rfl | rfl | rfl
    · obtain ⟨q, hq, e⟩ := prime_count (by decide : Nat.Prime 5) a (by omega)
      exact .inl ⟨q,p,hq,hp,by rw [e, pow_one, mul_comm]⟩
    · obtain ⟨q, hq, e⟩ := prime_count Nat.prime_two a (by omega)
      exact .inl ⟨p,q,hp,hq,by rw [show a = q by simpa using e]⟩
    · have e := (Nat.divisors_card_eq_one_iff a).mp (by omega)
      exact .inr ⟨p, by rw [e, mul_one]⟩

private lemma unique {p q r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (e : p^4*q = r^4*s) : p = r := by
  by_contra ne
  have cop := ((Nat.coprime_primes hp hr).mpr ne).pow_left 4 |>.pow_right 4
  have d := cop.dvd_of_dvd_mul_left (dvd_of_mul_right_eq _ e)
  rcases hs.eq_one_or_self_of_dvd _ d with small | eq
  · exact (one_lt_pow₀ hp.one_lt (by decide : (4 : ℕ) ≠ 0)).ne' small
  have d' : p ∣ s := by rw [← eq]; exact dvd_pow_self _ (by decide)
  have ep := (hs.eq_one_or_self_of_dvd p d').resolve_left hp.ne_one
  have lt : p^1 < p^4 := pow_lt_pow_right₀ hp.one_lt (by decide)
  rw [pow_one, eq, ep] at lt
  exact lt.false

theorem pool_card (n : ℕ) :
    (pool n).card = ∑ p ∈ n.primesLE, (n / p^4).primeCounting := by
  have dis : (↑n.primesLE : Set ℕ).PairwiseDisjoint (row n) := by
    intro p hp r hr ne
    apply disjoint_left.mpr
    intro a h₁ h₂
    obtain ⟨q, _, rfl⟩ := mem_image.mp h₁
    obtain ⟨s, hs, e⟩ := mem_image.mp h₂
    exact ne (unique (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hr).2
      (Nat.mem_primesLE.mp hs).2 e.symm)
  rw [pool, card_biUnion dis]
  refine sum_congr rfl fun p hp => ?_
  rw [row, card_image_of_injective, Nat.primesLE_card_eq_primeCounting]
  exact mul_right_injective₀ (pow_ne_zero _ (Nat.mem_primesLE.mp hp).2.ne_zero)

/-! ## The digit exception -/

private def words (s : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => insert [] (s.biUnion fun d => (words s k).image (List.cons d))

private lemma word_count (s : Finset ℕ) (hs : s.card = 9) (k : ℕ) :
    (words s k).card + 1 ≤ 2 * 9^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have h : (s.biUnion fun d => (words s k).image (List.cons d)).card ≤
        9 * (words s k).card := by
      apply card_biUnion_le.trans
      refine (sum_le_sum (g := fun _ => (words s k).card)
        (fun d _ => card_image_le)).trans ?_
      simp [hs]
    rw [words, pow_succ]
    have b := card_insert_le [] (s.biUnion fun d => (words s k).image (List.cons d))
    omega

private lemma word_mem {s : Finset ℕ} {l : List ℕ} {k : ℕ}
    (hl : l.length ≤ k) (hs : ∀ d ∈ l, d ∈ s) : l ∈ words s k := by
  induction k generalizing l with
  | zero => simp at hl; simp [hl, words]
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons d l =>
      apply mem_insert_of_mem
      refine mem_biUnion.mpr ⟨d, hs d (by simp), mem_image.mpr ⟨l, ?_, rfl⟩⟩
      exact ih (by simpa using hl) fun i h => hs i (by simp [h])

private def shortWords (k : ℕ) :=
  (range 10).biUnion (fun d => words ((range 10).erase d) k)

private def missing (k : ℕ) : Finset ℕ :=
  (shortWords k).image (Nat.ofDigits 10)

private lemma missing_bound (k : ℕ) : (missing k).card ≤ 20 * 9^k := by
  apply card_image_le.trans
  apply card_biUnion_le.trans
  refine (sum_le_sum (g := fun _ => 2 * 9^k) fun d hd =>
    (Nat.le_succ _).trans (word_count _ ?_ k)).trans ?_
  · rw [card_erase_of_mem hd, card_range]
  · simp [← mul_assoc]

private lemma missing_mem {n m : ℕ} (hm : 0 < m) (le : m ≤ n) (hd : (digits m).card ≠ 10) :
    m ∈ missing (Nat.log 10 n + 1) := by
  have sub : digits m ⊆ range 10 := by
    intro d h
    exact mem_range.mpr (Nat.digits_lt_base (by decide) (List.mem_toFinset.mp h))
  have ne : digits m ⊂ range 10 := by
    refine ⟨sub, fun rev => hd ?_⟩
    rw [Subset.antisymm sub rev, card_range]
  obtain ⟨d, h, h'⟩ := exists_of_ssubset ne
  refine mem_image.mpr ⟨Nat.digits 10 m, mem_biUnion.mpr ⟨d,h,word_mem ?_ ?_⟩,
    Nat.ofDigits_digits 10 m⟩
  · rw [Nat.length_digits _ _ (by decide) hm.ne']
    exact Nat.succ_le_succ (Nat.log_monotone le)
  · intro a ha
    have hx : a ∈ digits m := List.mem_toFinset.mpr ha
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hx h', sub hx⟩

private def powers (k e : ℕ) := (range (9^k)).image (· ^ e)

private lemma power_mem {n p e : ℕ} (hp : 0 < p) (he : 2 ≤ e) (hle : p^e ≤ n) :
    p^e ∈ powers (Nat.log 10 n + 1) e := by
  refine mem_image.mpr ⟨p, mem_range.mpr ?_, rfl⟩
  let k := Nat.log 10 n + 1
  have h : p^2 < (9^k)^2 := calc
    p^2 ≤ p^e := Nat.pow_le_pow_right hp he
    _ ≤ n := hle
    _ < 10^k := Nat.lt_pow_succ_log_self (by decide) _
    _ ≤ (9^2)^k := Nat.pow_le_pow_left (by decide) k
    _ = (9^k)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  exact lt_of_not_ge fun hn => h.not_ge (Nat.pow_le_pow_left hn 2)

private lemma mem_pool {m n : ℕ} :
    m ∈ pool n ↔ m ≤ n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p^4*q := by
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp h
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    have a := (Nat.mem_primesLE.mp hp).2
    have b := Nat.mem_primesLE.mp hq
    exact ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (pow_pos a.pos 4)).mp b.1,
      p,q,a,b.2,rfl⟩
  · rintro ⟨h,p,q,hp,hq,rfl⟩
    have a : p ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) p).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans h)
    exact mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨a,hp⟩,
      mem_image.mpr ⟨q, Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le
        (pow_pos hp.pos 4)).mpr (by rwa [mul_comm]),hq⟩,rfl⟩⟩

/-- A uniform bound for the difference from the unrestricted prime-pair count. -/
theorem transfer (n : ℕ) :
    |((hits n).card : ℝ) - (pool n).card| ≤ 198 * 9^(Nat.log 10 n) := by
  let k := Nat.log 10 n + 1
  have h₁ : hits n ⊆ pool n ∪ missing k ∪ powers k 9 := by
    intro m h
    obtain ⟨a,hm,hd⟩ := mem_filter.mp h
    have b := Nat.le_of_lt_succ (mem_range.mp a)
    by_cases e : (digits m).card = 10
    · rcases ten m (hd.symm.trans e) with h | ⟨p, rfl⟩
      · exact mem_union_left _ (mem_union_left _ (mem_pool.mpr ⟨b,h⟩))
      · have hp : 0 < p := Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
        exact mem_union_right _ (power_mem hp (by decide) b)
    exact mem_union_left _ (mem_union_right _ (missing_mem hm b e))
  have h₂ : pool n ⊆ hits n ∪ missing k ∪ powers k 5 := by
    intro m h
    obtain ⟨b,p,q,hp,hq,rfl⟩ := mem_pool.mp h
    have pos := mul_pos (pow_pos hp.pos 4) hq.pos
    by_cases e : (digits (p^4*q)).card = 10
    · by_cases eq : p = q
      · subst q
        rw [← pow_succ] at b ⊢
        exact mem_union_right _ (power_mem hp.pos (by decide) b)
      have cp := (Nat.coprime_primes hp hq).mpr eq
      apply mem_union_left
      apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le b), pos, ?_⟩
      rw [e, split_count hp (hp.coprime_iff_not_dvd.mp cp), hq.divisors]
      simp [Ne.symm hq.ne_one]
    exact mem_union_left _ (mem_union_right _ (missing_mem pos b e))
  have upper (t : Finset ℕ) (j : ℕ) :
      (t ∪ missing k ∪ powers k j).card ≤ t.card + 198 * 9^(Nat.log 10 n) := by
    have a : (powers k j).card ≤ 9^k := card_image_le.trans_eq (card_range _)
    have b := missing_bound k
    rw [show 9^k = 9^(Nat.log 10 n) * 9 by rw [← pow_succ]] at a b
    have c := card_union_le t (missing k)
    have d := card_union_le (t ∪ missing k) (powers k j)
    omega
  have a := (card_le_card h₁).trans (upper _ _)
  have b := (card_le_card h₂).trans (upper _ _)
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact_mod_cast a
  · rw [sub_le_iff_le_add']
    exact_mod_cast b

/-! ## A summable majorant for the prime-pair sum -/

open Real

/-- The classical prime number theorem, in its counting form. -/
def PNT : Prop :=
  Tendsto (fun t : ℕ => (t.primeCounting : ℝ) * log t / t) atTop (𝓝 1)

private noncomputable def term (n p : ℕ) : ℝ :=
  if p.Prime then ((n / p^4).primeCounting : ℝ) * log n / n else 0

private noncomputable def weight (p : ℕ) : ℝ :=
  if p.Prime then 1 / (p : ℝ)^4 else 0

/-- The prime zeta value at 4. -/
noncomputable def P4 := ∑' p, weight p

theorem P4_pos : 0 < P4 := by
  have h (p : ℕ) : 0 ≤ weight p := by unfold weight; split <;> positivity
  have s : Summable weight := by
    apply Summable.of_nonneg_of_le h _ (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < (4 : ℕ)))
    intro p
    unfold weight
    split <;> first | exact le_rfl | positivity
  exact s.tsum_pos h 2 (by norm_num [weight, Nat.prime_two])

private lemma sum_term (n : ℕ) :
    ∑' p, term n p = (pool n).card * log n / n := by
  rw [tsum_eq_sum (s := n.primesLE), pool_card, Nat.cast_sum, sum_mul, div_eq_mul_inv, sum_mul]
  · refine sum_congr rfl fun p hp => ?_
    simp [term, (Nat.mem_primesLE.mp hp).2, div_eq_mul_inv]
  · intro p hp
    unfold term
    split
    next a =>
      have h : n < p := lt_of_not_ge fun h => hp (Nat.mem_primesLE.mpr ⟨h,a⟩)
      rw [Nat.div_eq_of_lt (h.trans_le (Nat.le_self_pow (by decide : 4 ≠ 0) p))]
      simp
    · rfl

private lemma ratio {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / n) atTop (𝓝 (1 / (d : ℝ))) := by
  have a := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have b := (tendsto_const_nhds (x := 1 / (d : ℝ))).sub a
  rw [sub_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' b tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (n : ℝ) < (n/d : ℕ) * (d : ℝ) + d := by
      exact_mod_cast Nat.lt_div_mul_add (a := n) hd
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : ((n/d : ℕ) : ℝ) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
    field_simp
    linarith

private lemma individual (pnt : PNT) (p : ℕ) :
    Tendsto (fun n : ℕ => term n p) atTop (𝓝 (weight p)) := by
  by_cases hp : p.Prime
  · have pp := hp.pos
    have h := Nat.tendsto_div_const_atTop (pow_pos pp 4).ne'
    have g := ratio (pow_pos pp 4)
    push_cast at g
    have l := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp h)
    have a := (g.log (by positivity)).div_atTop l
    unfold PNT at pnt
    have t := ((pnt.comp h).mul g).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub a)
    simp only [Function.comp_def, one_mul, sub_zero, mul_one] at t
    rw [weight, if_pos hp]
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_gt_atTop 1)] with n hn ht
    have b : (1 : ℝ) < (n / p^4 : ℕ) := by exact_mod_cast ht
    have z := log_pos b
    have y : (0 : ℝ) < (n / p^4 : ℕ) := by linarith
    rw [term, if_pos hp, log_div y.ne' (by positivity)]
    field_simp
    ring
  · simp [term, weight, hp]

private lemma prime_bound (pnt : PNT) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℕ, (t.primeCounting : ℝ) * log t ≤ c*t := by
  unfold PNT at pnt
  obtain ⟨c,hc⟩ := pnt.bddAbove_range
  refine ⟨max c 0, le_max_right _ _, fun t => ?_⟩
  rcases t.eq_zero_or_pos with rfl | ht
  · simp
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < t)).mp
  exact (hc (Set.mem_range_self t)).trans (le_max_left _ _)

private lemma majorant {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ t : ℕ, (t.primeCounting : ℝ) * log t ≤ c*t)
    {n : ℕ} (hn : 0 < n) (p : ℕ) :
    ‖term n p‖ ≤ (c+12) * (1 / (p : ℝ)^3) := by
  by_cases hp : p.Prime
  swap
  · rw [term, if_neg hp, norm_zero]
    positivity
  have pp := hp.pos
  have po : (1 : ℝ) ≤ p := by exact_mod_cast pp
  let t := n / p^4
  have lt : (t : ℝ)*(p : ℝ)^4 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (p^4)
  have nn := Real.log_natCast_nonneg n
  rw [term, if_pos hp, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change (t.primeCounting : ℝ) * log n / n ≤ _
  rcases t.eq_zero_or_pos with ht | ht
  · rw [ht, Nat.primeCounting_zero, Nat.cast_zero, zero_mul, zero_div]
    positivity
  have one : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have pc : (t.primeCounting : ℝ) ≤ 2*t := by
    have u : t.primesLE ⊆ range (t+1) :=
      fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hi).1)
    have b := card_le_card u
    rw [card_range, Nat.primesLE_card_eq_primeCounting] at b
    exact_mod_cast (show t.primeCounting ≤ 2*t by omega)
  have u : (n : ℝ) < (p : ℝ)^4 * (t+1 : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ n (pow_pos pp 4)
  have l : log n ≤ 4*(p : ℝ) + (2 + log t) := calc
    log n ≤ log ((p : ℝ)^4 * (2*t)) := by
      apply Real.log_le_log (by positivity)
      exact u.le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = 4 * log p + (log 2 + log t) := by
      rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity)
        (by positivity)]
      norm_num
    _ ≤ _ := by linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2),
      log_le_self (Nat.cast_nonneg (α := ℝ) p)]
  have h : (t.primeCounting : ℝ) * log n ≤ (c+12)*p*t := calc
    _ ≤ (t.primeCounting : ℝ) * (4*p + (2 + log t)) := by gcongr
    _ ≤ (2*t : ℝ) * (4*p + 2) + c*t := by
      linarith [mul_le_mul_of_nonneg_right pc (by positivity : 0 ≤ (4 : ℝ)*p+2), hb t]
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (show c + 4 ≤ (c+4)*p by nlinarith)
        (Nat.cast_nonneg (α := ℝ) t)]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr
  refine h.trans ?_
  calc
    _ = (c+12) * (1 / (p : ℝ)^3) * (t * (p : ℝ)^4) := by field_simp
    _ ≤ _ := by gcongr

theorem pair_limit (pnt : PNT) :
    Tendsto (fun n : ℕ => ((pool n).card : ℝ) * log n / n) atTop (𝓝 P4) := by
  obtain ⟨c,hc,hb⟩ := prime_bound pnt
  have s := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3 : ℕ))).mul_left (c+12)
  have t := tendsto_tsum_of_dominated_convergence s (individual pnt)
    ((eventually_gt_atTop 0).mono fun n hn => majorant hc hb hn)
  simpa only [sum_term, P4] using t

/-! ## From the count to the increasing enumeration -/

private lemma tiny :
    Tendsto (fun n : ℕ => 198 * 9^(Nat.log 10 n) * log n / n) atTop (𝓝 0) := by
  have unbounded : Tendsto (Nat.log 10) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact (eventually_ge_atTop (10^k)).mono fun n hn => Nat.le_log_of_pow_le (by decide) hn
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0 : ℝ) ≤ 9/10) (by norm_num)
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 9/10) (by norm_num)
  have b := (((h.add g).const_mul (198 * log 10))).comp unbounded
  simp only [Function.comp_def, pow_one, add_zero, mul_zero] at b
  refine squeeze_zero_norm' ?_ b
  filter_upwards [eventually_gt_atTop 0] with n hn
  let k := Nat.log 10 n
  have nn := Real.log_natCast_nonneg n
  have hl : (10 : ℝ)^k ≤ n := by exact_mod_cast Nat.pow_log_le_self 10 hn.ne'
  have hu : (n : ℝ) ≤ 10^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 10) (by decide) n).le
  have lu := Real.log_le_log (by positivity) hu
  rw [log_pow] at lu
  push_cast at lu
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 198 * 9^k * (((k : ℝ)+1)*log 10) / 10^k := by gcongr
    _ = _ := by dsimp [k]; rw [div_pow]; ring

/-- Asymptotic counting theorem, before inversion. -/
theorem count_limit (pnt : PNT) :
    Tendsto (fun n : ℕ => ((hits n).card : ℝ) * log n / n) atTop (𝓝 P4) := by
  have d : Tendsto (fun n : ℕ =>
      (((hits n).card : ℝ) - (pool n).card) * log n / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ tiny
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg n),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (transfer n) (Real.log_natCast_nonneg n)) (by positivity)
  simpa [sub_mul, sub_div] using d.add (pair_limit pnt)

private lemma log_over :
    Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem infinite (pnt : PNT) : (Set.ofPred qualifies).Infinite := by
  intro hf
  have u := (log_over.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
    (hf.toFinset.card : ℝ)
  rw [mul_zero] at u
  have bad : Tendsto (fun n : ℕ => ((hits n).card : ℝ) * log n / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ u
    intro n
    have le : (hits n).card ≤ hf.toFinset.card := by
      simpa [Nat.count_eq_card_filter_range, hits] using Nat.count_le_card hf (n+1)
    have nn := Real.log_natCast_nonneg n
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Function.comp_apply, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le) nn) (by positivity)
  exact P4_pos.ne (tendsto_nhds_unique bad (count_limit pnt))

/-- The indexing in A132077 starts at one. -/
noncomputable def a (n : ℕ) := Nat.nth qualifies (n-1)

theorem index (pnt : PNT) {n : ℕ} (hn : 0 < n) :
    qualifies (a n) ∧ (hits (a n)).card = n := by
  refine ⟨Nat.nth_mem_of_infinite (infinite pnt) _, ?_⟩
  rw [hits, ← Nat.count_eq_card_filter_range, a,
    Nat.count_nth_succ (fun hf => ((infinite pnt) hf).elim), Nat.sub_add_cancel hn]

/-- Greathouse's conjecture for A132077, using only the ordinary PNT. -/
theorem asymptotic (pnt : PNT) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n * log n)) atTop (𝓝 (1 / P4)) := by
  have ha : Tendsto a atTop atTop :=
    (Nat.nth_strictMono (infinite pnt)).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  have l : Tendsto (fun n : ℕ => log (a n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have c : Tendsto (fun n : ℕ => (n : ℝ) * log (a n) / a n) atTop (𝓝 P4) := by
    apply ((count_limit pnt).comp ha).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_def, (index pnt hn).2]
  -- Taking logs of the positive normalized count gives log n / log a(n) → 1.
  have t : Tendsto (fun n : ℕ => log n / log (a n)) atTop (𝓝 1) := by
    have s := (((c.log P4_pos.ne').div_atTop l).sub (log_over.comp l)).const_add 1
    rw [sub_zero, add_zero] at s
    apply s.congr'
    filter_upwards [eventually_gt_atTop 0, ha.eventually (eventually_gt_atTop 1)] with n hn ht
    have h : (1 : ℝ) < a n := by exact_mod_cast ht
    have b : (0 : ℝ) < a n := by linarith
    have hl := Real.log_pos h
    rw [Real.log_div (by positivity) b.ne', Real.log_mul (by positivity) hl.ne',
      Function.comp_apply]
    field_simp
    ring
  have main := (c.mul t).inv₀ (by simpa using P4_pos.ne')
  rw [mul_one, ← one_div] at main
  apply main.congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 1)] with n ht
  have hl := Real.log_pos (by exact_mod_cast ht : (1 : ℝ) < a n)
  rw [mul_comm _ (log n / log (a n)), ← mul_div_assoc, mul_comm (n : ℝ),
    ← mul_assoc, div_mul_cancel₀ _ hl.ne', mul_comm, inv_div]

end DecimalDivisors
