import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mean number of preimages under subtraction of the largest proper divisor

A074093, Amarnath Murthy. We prove Benoit Cloitre's average order.
The limit is obtained by truncating the least-factor classes. Each fixed
class is periodic, and all larger classes share a single short interval.
-/

namespace DivisorPreimage

open Finset Filter Topology

variable {n j k d r : ℕ}

/-- The cofactor of the smallest prime factor. -/
def top (k : ℕ) := k / k.minFac

def gap (k : ℕ) := k - top k

private theorem two (hk : 2 ≤ k) : 2 ≤ k.minFac := (Nat.minFac_prime (by omega)).two_le

theorem largest (hk : 2 ≤ k) :
    IsGreatest {d | d ∣ k ∧ d < k} (top k) := by
  refine ⟨⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd _), Nat.div_lt_self (by omega) (two hk)⟩, ?_⟩
  rintro d ⟨hd, hlt⟩
  have h := Nat.mul_div_cancel' hd
  have he : 2 ≤ k / d := by
    by_contra! hb
    have hp := Nat.div_pos (le_of_lt hlt) (Nat.pos_of_dvd_of_pos hd (by omega))
    rw [show k / d = 1 by omega, Nat.mul_one] at h
    omega
  rw [top, Nat.le_div_iff_mul_le (Nat.minFac_pos _)]
  exact (Nat.mul_le_mul_left d (Nat.minFac_le_of_dvd he (Nat.div_dvd_of_dvd hd))).trans h.le

private theorem gap_bounds (hk : 2 ≤ k) : 1 ≤ gap k ∧ gap k ≤ k ∧ k ≤ 2 * gap k := by
  have h := Nat.div_le_div_left (a := k) (two hk) (by decide)
  have := Nat.div_lt_self (show 0 < k by omega) (two hk)
  have := Nat.div_pos (Nat.minFac_le (n := k) (by omega)) (Nat.minFac_pos k)
  unfold gap top
  omega

def preimages (j : ℕ) : Finset ℕ := (Icc 2 (2 * j)).filter fun k => gap k = j

theorem mem_preimages : k ∈ preimages j ↔ 2 ≤ k ∧ gap k = j := by
  simp only [preimages, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨h, e⟩ => ⟨⟨h, e ▸ (gap_bounds h).2.2⟩, e⟩⟩

def a (j : ℕ) := (preimages j).card

def total (n : ℕ) := ∑ j ∈ Icc 1 n, a j

/-- Index the extra preimages k>n by k=n+1+i. -/
def extra (n : ℕ) := (range n).filter fun i => gap (n + 1 + i) ≤ n

theorem decompose (hn : 0 < n) : total n = n - 1 + (extra n).card := by
  have hf (j : ℕ) (hj : j ∈ Icc 1 n) :
      a j = ((Icc 2 (2 * n)).filter fun k => gap k = j).card := by
    unfold a
    apply congrArg Finset.card
    ext k
    have := mem_Icc.mp hj
    rw [mem_preimages, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hk, e⟩
      have := gap_bounds hk
      omega
    · tauto
  rw [total, sum_congr rfl hf, sum_card_fiberwise_eq_card_filter]
  let s := (Icc 2 (2 * n)).filter fun k => gap k ∈ Icc 1 n
  rw [← card_filter_add_card_filter_not (s := s) (fun k => k ≤ n)]
  have hs : s.filter (fun k => k ≤ n) = Icc 2 n := by
    ext k
    simp only [s, mem_filter, mem_Icc]
    by_cases hk : 2 ≤ k
    · have := gap_bounds hk
      omega
    · tauto
  rw [hs, Nat.card_Icc, show n + 1 - 2 = n - 1 by omega]
  congr 1
  refine card_bij' (fun k _ => k - (n + 1)) (fun i _ => n + 1 + i) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [s, extra, mem_filter, mem_Icc, mem_range] at *
    rw [Nat.add_sub_of_le (show n + 1 ≤ k by omega)]
    omega
  · intro i hi
    have := gap_bounds (k := n + 1 + i) (by omega)
    simp only [s, extra, mem_filter, mem_Icc, mem_range] at *
    omega
  · intro k hk
    simp only [s, mem_filter] at hk
    omega
  · intro i _
    omega

private theorem window (hd : 2 ≤ d) (he : (n + 1 + j).minFac = d) :
    gap (n + 1 + j) ≤ n ↔ j < n / (d - 1) := by
  rw [gap, top, he, Nat.sub_le_iff_le_add, Nat.lt_iff_add_one_le,
    Nat.le_div_iff_mul_le (by omega), Nat.mul_sub, Nat.mul_one]
  have h : j + 1 ≤ (j + 1) * d := Nat.le_mul_of_pos_right _ (by omega)
  have hl := Nat.le_div_iff_mul_le (x := j + 1) (y := n + 1 + j) (k := d) (by omega)
  omega

def hits (d start len : ℕ) :=
  ((range len).filter fun i => (start + i).minFac = d).card

def truncated (r n : ℕ) := ∑ d ∈ Icc 2 r, hits d (n + 1) (n / (d - 1))

private theorem split_classes (r n : ℕ) :
    (extra n).card = truncated r n +
      ((extra n).filter fun i => (n + 1 + i).minFac ∉ Icc 2 r).card := by
  rw [truncated]
  have he (d : ℕ) (hd : d ∈ Icc 2 r) : hits d (n + 1) (n / (d - 1)) =
      ((extra n).filter fun i => (n + 1 + i).minFac = d).card := by
    unfold hits
    apply congrArg Finset.card
    ext i
    simp only [extra, mem_filter, mem_range]
    by_cases e : (n + 1 + i).minFac = d
    · rw [window (mem_Icc.mp hd).1 e]
      have := Nat.div_le_self n (d - 1)
      omega
    · tauto
  rw [sum_congr rfl he, sum_card_fiberwise_eq_card_filter]
  exact (card_filter_add_card_filter_not (s := extra n)
    (fun i => (n + 1 + i).minFac ∈ Icc 2 r)).symm

/-- All omitted classes fit in the same interval. Their members are odd,
so dividing their offsets by two still gives an injection. -/
theorem tail_bound (hn : 0 < n) (hr : 2 ≤ r) :
    truncated r n ≤ (extra n).card ∧
    (extra n).card ≤ truncated r n + (n / r + 1) / 2 := by
  let s := (extra n).filter fun i => (n + 1 + i).minFac ∉ Icc 2 r
  have info (i : ℕ) (hi : i ∈ s) : i < n / r ∧ (n + 1 + i) % 2 = 1 := by
    simp only [s, extra, mem_filter, mem_range, mem_Icc] at hi
    have hd := two (k := n + 1 + i) ((Nat.succ_le_succ hn).trans (Nat.le_add_right _ _))
    have hg := (window hd rfl).mp hi.1.2
    have hmin : r < (n + 1 + i).minFac := by omega
    refine ⟨hg.trans_le (Nat.div_le_div_left (by omega) (by omega)), ?_⟩
    by_contra! e
    have h₂ : 2 ∣ n + 1 + i := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.minFac_le_of_dvd (by decide) h₂
    omega
  have hs : s.card ≤ (range ((n / r + 1) / 2)).card := by
    refine card_le_card_of_injOn (fun i => i / 2) ?_ ?_
    · intro i hi
      have := (info i hi).1
      apply mem_range.mpr
      change i / 2 < (n / r + 1) / 2
      omega
    · intro i hi j hj h
      have := (info i hi).2
      have := (info j hj).2
      change i / 2 = j / 2 at h
      omega
  rw [card_range] at hs
  rw [split_classes r n]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hs _⟩

/-- A smaller common period for the first few classes keeps the exact
decimal enclosure inexpensive to verify. -/
def period (d : ℕ) := if d ≤ 7 then 420 else d.factorial

private theorem period_pos (d : ℕ) : 0 < period d := by
  unfold period
  split
  · decide
  · exact Nat.factorial_pos _

private theorem divides_period (hj : 0 < j) (h : j ≤ d) : j ∣ period d := by
  unfold period
  split
  · have check : ∀ i : Fin 8, 0 < i.val → i.val ∣ 420 := by decide
    exact check ⟨j, by omega⟩ hj
  · exact Nat.dvd_factorial hj h

private theorem periodic (hd : 2 ≤ d) (k : ℕ) :
    (k + period d).minFac = d ↔ k.minFac = d := by
  have bound := period_pos d
  constructor
  · intro h
    have hh := Nat.minFac_dvd (k + period d)
    rw [h] at hh
    have hk := (Nat.dvd_add_iff_left (divides_period (by omega) le_rfl)).mpr hh
    have hs := Nat.minFac_le_of_dvd hd hk
    have ht : k ≠ 1 := by
      rintro rfl
      have := Nat.le_of_dvd (by decide) hk
      omega
    have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime ht).two_le
      (dvd_add (Nat.minFac_dvd k) (divides_period (Nat.minFac_pos _) hs))
    omega
  · intro h
    have hk : d ∣ k := h ▸ Nat.minFac_dvd k
    have hs := Nat.minFac_le_of_dvd hd (dvd_add hk (divides_period (by omega) le_rfl))
    have hp : 2 ≤ k + period d := by
      have := Nat.le_of_dvd bound (divides_period (d := d) (by omega) le_rfl)
      omega
    have hle := Nat.minFac_le_of_dvd (two hp)
      ((Nat.dvd_add_iff_left (divides_period (Nat.minFac_pos _) hs)).mpr (Nat.minFac_dvd _))
    omega

private theorem hits_add (d start a b : ℕ) :
    hits d start (a + b) = hits d start a + hits d (start + a) b := by
  simp only [hits, card_filter, sum_range_add, Nat.add_assoc]

private theorem hits_le (d start len : ℕ) : hits d start len ≤ len := by
  exact (card_filter_le ..).trans (card_range _).le

private theorem block (hd : 2 ≤ d) (start : ℕ) :
    hits d start (period d) = hits d 0 (period d) := by
  induction start with
  | zero => rfl
  | succ n ih =>
    have e : hits d n 1 = hits d (n + period d) 1 := by
      simp only [hits, card_filter, range_one, sum_singleton, Nat.add_zero, periodic hd n]
    have he := hits_add d n 1 (period d)
    rw [Nat.add_comm 1, hits_add, e] at he
    omega

private theorem blocks (hd : 2 ≤ d) (start q : ℕ) :
    hits d start (period d * q) = q * hits d 0 (period d) := by
  induction q with
  | zero => simp [hits]
  | succ q ih =>
    rw [Nat.mul_succ, hits_add, ih, block hd (start + period d * q), Nat.succ_mul]

noncomputable section

/-- The fraction of starts in class d, multiplied by the relative window length. -/
def weight (d : ℕ) : ℝ :=
  (hits d 0 (period d) : ℝ) / (↑((d - 1) * period d : ℕ) : ℝ)

private theorem estimate (n : ℕ) (hd : 2 ≤ d) :
    |(hits d (n + 1) (n / (d - 1)) : ℝ) - n * weight d| ≤ period d := by
  let q := n / ((d - 1) * period d)
  let t := n / (d - 1) % period d
  let b := hits d 0 (period d)
  have hp := period_pos d
  have hp' : 0 < (d - 1) * period d := Nat.mul_pos (by omega) hp
  have split : n / (d - 1) = period d * q + t := by
    unfold t q
    rw [← Nat.div_div_eq_div_mul, Nat.div_add_mod]
  have he : hits d (n + 1) (n / (d - 1)) =
      q * b + hits d (n + 1 + period d * q) t := by
    conv_lhs => rw [split, hits_add, blocks hd]
  have hh : hits d (n + 1 + period d * q) t ≤ period d :=
    (hits_le ..).trans (Nat.mod_lt _ hp).le
  have hq : q * ((d - 1) * period d) ≤ n := Nat.div_mul_le_self ..
  have hq' : n ≤ (q + 1) * ((d - 1) * period d) :=
    ((Nat.div_lt_iff_lt_mul hp').mp (Nat.lt_succ_self q)).le
  have hb : (b : ℝ) ≤ period d := by exact_mod_cast hits_le d 0 (period d)
  have lo : (q : ℝ) * b ≤ n * weight d := by
    rw [weight, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hp' :
        (0 : ℝ) < ↑((d - 1) * period d : ℕ))]
    rw [mul_right_comm]
    exact_mod_cast Nat.mul_le_mul_right b hq
  have hi : (n : ℝ) * weight d ≤ (q + 1 : ℝ) * b := by
    rw [weight, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hp' :
        (0 : ℝ) < ↑((d - 1) * period d : ℕ))]
    rw [mul_right_comm ((q : ℝ) + 1)]
    exact_mod_cast Nat.mul_le_mul_right b hq'
  rw [he, Nat.cast_add, Nat.cast_mul, abs_le]
  have ht : (hits d (n + 1 + period d * q) t : ℝ) ≤ period d := by exact_mod_cast hh
  have hz := Nat.cast_nonneg (α := ℝ) (hits d (n + 1 + period d * q) t)
  constructor <;> linarith

def partialMean (r : ℕ) : ℝ := 1 + ∑ d ∈ Icc 2 r, weight d

private def overhead (r : ℕ) : ℝ := 1 + ∑ d ∈ Icc 2 r, (period d : ℝ)

private theorem budget (r : ℕ) : 0 < overhead r := by
  unfold overhead
  positivity

theorem finite_bounds (hn : 0 < n) (hr : 2 ≤ r) :
    n * partialMean r - overhead r ≤ (total n : ℝ) ∧
    (total n : ℝ) ≤ n * (partialMean r + 1 / (2 * (r : ℝ))) + overhead r := by
  have ht : |(truncated r n : ℝ) - (n : ℝ) * ∑ d ∈ Icc 2 r, weight d| ≤
      ∑ d ∈ Icc 2 r, (period d : ℝ) := by
    rw [truncated, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => estimate n (mem_Icc.mp hd).1)
  obtain ⟨h₁, h₂⟩ := abs_le.mp ht
  obtain ⟨hlo, hhi⟩ := tail_bound hn hr
  have lo : (truncated r n : ℝ) ≤ (extra n).card := by exact_mod_cast hlo
  have hi : ((extra n).card : ℝ) ≤ (truncated r n : ℝ) + ↑((n / r + 1) / 2 : ℕ) := by
    exact_mod_cast hhi
  have hhalf : (↑((n / r + 1) / 2 : ℕ) : ℝ) * 2 ≤ ↑(n / r : ℕ) + (1 : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (n / r + 1) 2
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hf : (↑(n / r : ℕ) : ℝ) ≤ (n : ℝ) / r := by
    rw [le_div_iff₀ hr']
    exact_mod_cast Nat.div_mul_le_self n r
  rw [decompose hn, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one, partialMean, overhead,
    show (n : ℝ) * (1 + (∑ d ∈ Icc 2 r, weight d) + 1 / (2 * (r : ℝ))) =
      n * (1 + ∑ d ∈ Icc 2 r, weight d) + ((n : ℝ) / r) / 2 by ring]
  constructor <;> linarith

private theorem compare_estimates {s : ℕ} (hs : 2 ≤ s) (hr : 2 ≤ r) :
    partialMean s ≤ partialMean r + 1 / (2 * (r : ℝ)) := by
  by_contra! h
  have hp := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt ((overhead s + overhead r) /
    (partialMean s - (partialMean r + 1 / (2 * (r : ℝ)))))
  have hz := (div_lt_iff₀ hp).mp hn
  have hsn := budget s
  have hrn := budget r
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hz; linarith)
  have hleft := (finite_bounds hpos hs).1
  have hright := (finite_bounds hpos hr).2
  linarith

def mean : ℝ := sSup (partialMean '' Set.Ici 2)

theorem brackets (hr : 2 ≤ r) :
    partialMean r ≤ mean ∧ mean ≤ partialMean r + 1 / (2 * (r : ℝ)) := by
  have hu : ∀ x ∈ partialMean '' Set.Ici 2, x ≤ partialMean r + 1 / (2 * (r : ℝ)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact compare_estimates hs hr
  have hm : partialMean r ∈ partialMean '' Set.Ici 2 := ⟨r, hr, rfl⟩
  exact ⟨le_csSup ⟨_, hu⟩ hm, csSup_le ⟨_, hm⟩ hu⟩

theorem average :
    Tendsto (fun n : ℕ => (total n : ℝ) / n) atTop (𝓝 mean) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max (2 : ℝ) (1 / ε))
  obtain ⟨hr₂, hrε⟩ := max_lt_iff.mp hr
  have h₂ : 2 ≤ r := by exact_mod_cast hr₂.le
  have hεr : 1 / (2 * (r : ℝ)) < ε / 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * r)]
    linarith [(div_lt_iff₀ hε).mp hrε]
  obtain ⟨N, hN⟩ := exists_nat_gt (overhead r / (ε / 2))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hNn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsmall : overhead r < (n : ℝ) * (ε / 2) :=
    (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp (hN.trans_le (by exact_mod_cast hNn))
  obtain ⟨ha, hb⟩ := finite_bounds hn h₂
  obtain ⟨hc, hd⟩ := brackets h₂
  have hlo := mul_le_mul_of_nonneg_left hc hn'.le
  have hhi := mul_le_mul_of_nonneg_left hd hn'.le
  have htail := mul_lt_mul_of_pos_left hεr hn'
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hn', div_lt_iff₀ hn']
  constructor <;> linarith

private theorem seven : partialMean 7 = 506 / 315 := by
  have e₂ : hits 2 0 420 = 210 := by decide +kernel
  have e₃ : hits 3 0 420 = 70 := by decide +kernel
  have e₄ : hits 4 0 420 = 0 := by decide +kernel
  have e₅ : hits 5 0 420 = 28 := by decide +kernel
  have e₆ : hits 6 0 420 = 0 := by decide +kernel
  have e₇ : hits 7 0 420 = 16 := by decide +kernel
  unfold partialMean
  rw [sum_Icc_succ_top (b := 6) (by decide), sum_Icc_succ_top (b := 5) (by decide),
    sum_Icc_succ_top (b := 4) (by decide), sum_Icc_succ_top (b := 3) (by decide),
    sum_Icc_succ_top (b := 2) (by decide), Icc_self, sum_singleton]
  norm_num [weight, period, e₂, e₃, e₄, e₅, e₆, e₇]

theorem leading_digit : 1.6 < mean ∧ mean < 1.7 := by
  obtain ⟨h, g⟩ := brackets (r := 7) (by decide)
  rw [seven] at h g
  constructor <;> norm_num at * <;> linarith

/-- Cloitre's asymptotic equivalence, with its normalization explicit. -/
theorem asymptotic : Tendsto (fun n : ℕ => (total n : ℝ) / (mean * n)) atTop (𝓝 1) := by
  have h : mean ≠ 0 := by linarith [leading_digit.1]
  have e := average.div_const mean
  rw [div_self h] at e
  simpa only [div_div, mul_comm mean] using e

/-- The odd fibers are singletons. -/
theorem odd (j : ℕ) : a (2 * j + 1) = 1 := by
  have e : preimages (2 * j + 1) = {2 * (2 * j + 1)} := by
    ext k
    rw [mem_preimages, mem_singleton]
    constructor
    · rintro ⟨hk, he⟩
      have h := Nat.minFac_prime (show k ≠ 1 by omega)
      have heq : k.minFac * top k = k := Nat.mul_div_cancel' (Nat.minFac_dvd _)
      have htop := (largest hk).1.2
      unfold gap at he
      rcases h.eq_two_or_odd with h₂ | hodd
      · rw [h₂] at heq
        omega
      · have hu : k.minFac = 2 * (k.minFac / 2) + 1 := by omega
        rw [hu, add_mul, one_mul, mul_assoc] at heq
        omega
    · rintro rfl
      have h : (2 * (2 * j + 1)).minFac = 2 :=
        le_antisymm (Nat.minFac_le_of_dvd (by decide) (dvd_mul_right _ _)) (two (by omega))
      unfold gap top
      rw [h]
      omega
  rw [a, e, card_singleton]

end

end DivisorPreimage
