import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Exact periods for a circular digit constraint (A336668 and A336669)

A nonzero digit forces copies of itself at all forward multiples of its
value. A zero can be recovered from the complement of these forced positions.
We work with periodic extensions of finite words to keep restriction and
repetition literal inclusions, and also prove the finite-word formulation.
-/

namespace CircularDigits

open Function

variable {b n m d p : ℕ} {f : ℕ → Fin b}

def Jump (f : ℕ → Fin b) := ∀ i, f (i + (f i).val) = f i

/-- Admissible infinite repetitions with a nonzero leading digit. -/
def words (b n : ℕ) : Set (ℕ → Fin b) :=
  {f | 0 < (f 0).val ∧ Jump f ∧ Periodic f n}

noncomputable def count (b n : ℕ) := (words b n).ncard

private lemma times (h : Periodic f n) (k : ℕ) : Periodic f (k * n) := by
  simpa using h.nat_mul k

private lemma multiple (h : Periodic f n) (hd : n ∣ m) : Periodic f m := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_comm]
  exact times h k

private lemma reduce (h : Periodic f n) (i : ℕ) : f (i % n) = f i := by
  calc
    f (i % n) = f (i % n + i / n * n) := (times h _ _).symm
    _ = f i := by rw [Nat.mod_add_div' i n]

private lemma gcd_period (hn : Periodic f n) (hm : Periodic f m) :
    Periodic f (n.gcd m) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases h : n = 0
    · simpa [h]
    rw [Nat.gcd_rec]
    apply ih _ (Nat.mod_lt _ (by omega)) _ hn
    intro i
    rw [← times hn (m / n) (i + m % n), Nat.add_assoc, Nat.mod_add_div', hm]

private lemma determined (hu : Periodic f n) {g : ℕ → Fin b} (hv : Periodic g n)
    (h : ∀ i, i < n → f i = g i) (hn : 0 < n) : f = g := by
  funext i
  rw [← reduce hu i, ← reduce hv i]
  exact h _ (Nat.mod_lt i hn)

theorem finite (b : ℕ) (hn : 0 < n) : (words b n).Finite := by
  let take := fun (f : ℕ → Fin b) (i : Fin n) => f i
  apply Set.Finite.of_finite_image (f := take) (Set.toFinite _)
  intro f hf g hg he
  exact determined hf.2.2 hg.2.2 (fun i hi => congrFun he ⟨i, hi⟩) hn

/-- Literal test of every digit of a word, wrapping its destination mod n. -/
def test (hn : 0 < n) (w : Fin n → Fin b) :=
  0 < (w ⟨0, hn⟩).val ∧ ∀ i : Fin n,
    w ⟨(i.val + (w i).val) % n, Nat.mod_lt _ hn⟩ = w i

theorem count_words (b : ℕ) (hn : 0 < n) :
    count b n = {w : Fin n → Fin b | test hn w}.ncard := by
  apply Set.ncard_congr (fun f _ (i : Fin n) => f i)
  · intro f hf
    refine ⟨hf.1, fun i => ?_⟩
    exact (reduce hf.2.2 _).trans (hf.2.1 i)
  · intro f g hf hg he
    exact determined hf.2.2 hg.2.2 (fun i hi => congrFun he ⟨i, hi⟩) hn
  · intro w hw
    let g (i : ℕ) := w ⟨i % n, Nat.mod_lt _ hn⟩
    have e (i : Fin n) : g i.val = w i := by simp [g, Nat.mod_eq_of_lt i.isLt]
    have hg : g ∈ words b n := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [g] using hw.1
      · intro i
        have h := hw.2 ⟨i % n, Nat.mod_lt _ hn⟩
        simpa [g, Nat.mod_add_mod] using h
      · intro i
        simp [g]
    exact ⟨g, hg, funext e⟩

/-! ## The period forced by the nonzero digits -/

def Common (b p : ℕ) := ∀ d, 0 < d → d < b → d ∣ p

private lemma copies (h : Jump f) (i k : ℕ) :
    f (i + (f i).val * k) = f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := h (i + (f i).val * k)
    rw [ih] at t
    rwa [Nat.mul_succ, ← Nat.add_assoc]

private lemma forced (h : Jump f) (hp : Common b p) {i : ℕ} (hi : 0 < (f i).val) :
    f (i + p) = f i := by
  obtain ⟨k, rfl⟩ := hp _ hi (f i).isLt
  exact copies h _ _

/-- Zero need not move under its own rule. If the translated position held a
positive digit, that digit would propagate forward all the way back. -/
theorem universal (hn : 0 < n) (hp : Common b p) (hf : f ∈ words b n) :
    Periodic f p := by
  intro i
  by_cases e : 0 < (f i).val
  · exact forced hf.2.1 hp e
  by_cases e' : 0 < (f (i + p)).val
  · have hm : Common b (p * (n - 1)) := fun d hd hdb => dvd_mul_of_dvd_left (hp d hd hdb) _
    have h := forced hf.2.1 hm e'
    have eq : i + p + p * (n - 1) = i + p * n := by
      rw [Nat.add_assoc, add_comm p, ← Nat.mul_succ, show (n - 1).succ = n by omega]
    rw [eq, times hf.2.2 p] at h
    exact h.symm
  · exact Fin.ext (by omega)

lemma include_words (h : n ∣ m) : words b n ⊆ words b m :=
  fun _ hf => ⟨hf.1, hf.2.1, multiple hf.2.2 h⟩

theorem word_reduction (hn : 0 < n) (hp : Common b p) :
    words b n = words b (n.gcd p) := by
  refine Set.Subset.antisymm ?_ (include_words (Nat.gcd_dvd_left _ _))
  intro f hf
  exact ⟨hf.1, hf.2.1, gcd_period hf.2.2 (universal hn hp hf)⟩

theorem gcd_count (hn : 0 < n) (hp : Common b p) :
    count b n = count b (n.gcd p) := by
  unfold count
  rw [word_reduction hn hp]

/-! ## Detecting every missing divisibility by a sparse word -/

private lemma witness (hd : 0 < d) (hdb : d < b) (hm : d ∣ m) (hn : ¬d ∣ n) :
    ∃ f, f ∈ words b m ∧ f ∉ words b n := by
  let f : ℕ → Fin b := fun i =>
    if d ∣ i then ⟨d, hdb⟩ else ⟨0, by omega⟩
  have period : Periodic f d := by
    intro i
    simp [f, ← Nat.dvd_add_iff_left (dvd_refl d)]
  refine ⟨f, ⟨by simpa [f] using hd, ?_, multiple period hm⟩, ?_⟩
  · intro i
    by_cases hi : d ∣ i
    · have e : (f i).val = d := by simp [f, hi]
      rw [e, period]
    · have e : (f i).val = 0 := by simp [f, hi]
      rw [e, add_zero]
  · intro e
    have h := congrArg Fin.val (e.2.2 0)
    simp [f, hn] at h
    omega

theorem strict (hm : 0 < m) (h : n ∣ m)
    (hd : 0 < d) (hdb : d < b) (he : d ∣ m) (hn : ¬d ∣ n) :
    count b n < count b m := by
  obtain ⟨f, hf, hh⟩ := witness hd hdb he hn
  exact Set.ncard_lt_ncard ⟨include_words h, fun eq => hh (eq hf)⟩ (finite b hm)

def IsPeriod (b p : ℕ) := ∀ n, 0 < n → count b (n + p) = count b n

def TailPeriod (b p : ℕ) := ∃ N, ∀ n, N ≤ n → 0 < n → count b (n + p) = count b n

lemma common_period (h : Common b p) : IsPeriod b p := by
  intro n hn
  rw [gcd_count (show 0 < n + p by omega) h, Nat.gcd_add_self_left]
  exact (gcd_count hn h).symm

lemma necessary (hp : TailPeriod b p) : Common b p := by
  obtain ⟨N, h⟩ := hp
  let L := b.factorial * (N + 1)
  have hl : N + 1 ≤ L := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have pos : 0 < L := by omega
  have hL : Common b L := fun d hd hdb =>
    dvd_mul_of_dvd_left (Nat.dvd_factorial hd hdb.le) _
  have eq := h L (by omega) pos
  rw [gcd_count (show 0 < L + p by omega) hL, add_comm L p, Nat.gcd_add_self_left] at eq
  intro d hd hdb
  by_contra! he
  have e : ¬d ∣ p.gcd L := fun H => he (dvd_trans H (Nat.gcd_dvd_left _ _))
  exact (strict pos (Nat.gcd_dvd_right _ _) hd hdb (hL _ hd hdb) e).ne eq

/-- Every eventual period is a period starting from length one. -/
theorem periods (b p : ℕ) : TailPeriod b p ↔ Common b p := by
  exact ⟨necessary, fun h => ⟨0, fun n _ => common_period h n⟩⟩

theorem decimal_common : Common 10 2520 := by
  intro d hd hdb
  interval_cases d <;> decide

/-- Sigrist's conjecture, with n=0 deliberately excluded. -/
theorem decimal_count (hn : 0 < n) : count 10 n = count 10 (n.gcd 2520) :=
  gcd_count hn decimal_common

theorem decimal_period (p : ℕ) : TailPeriod 10 p ↔ 2520 ∣ p := by
  rw [periods]
  constructor
  · intro h
    have h₈ := h 8 (by decide) (by decide)
    have h₉ := h 9 (by decide) (by decide)
    have h₅ := h 5 (by decide) (by decide)
    have h₇ := h 7 (by decide) (by decide)
    omega
  · exact fun h d hd hdb => dvd_trans (decimal_common _ hd hdb) h

/-- If L is a common multiple, reaching its count already forces every
nonzero digit to divide n. -/
theorem maximum (hn : 0 < n) (hm : 0 < m) (h : Common b m) :
    count b n ≤ count b m ∧ (count b n = count b m ↔ Common b n) := by
  have incl : words b n ⊆ words b m := by
    rw [word_reduction hn h]
    exact include_words (Nat.gcd_dvd_right _ _)
  refine ⟨Set.ncard_le_ncard incl (finite _ hm), ?_⟩
  constructor
  · intro e d hd hdb
    by_contra! he
    rw [gcd_count hn h] at e
    exact (strict hm (Nat.gcd_dvd_right n m) hd hdb (h d hd hdb)
      (fun u => he (dvd_trans u (Nat.gcd_dvd_left n m)))).ne e
  · intro hn'
    rw [gcd_count hn h, gcd_count (n := m) hm hn', Nat.gcd_comm]

theorem decimal_maximum (hn : 0 < n) : count 10 n ≤ count 10 2520 ∧
    (count 10 n = count 10 2520 ↔ 2520 ∣ n) := by
  rw [← decimal_period, periods]
  exact maximum hn (by decide) decimal_common

end CircularDigits
