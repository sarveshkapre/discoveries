import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# No limiting frequency of 1 in A399927

The gap counts follow Untch's recursion. See the README for the distance
rule and its lexicographic interpretation. Two finite bounds bootstrap
to opposite inequalities on unbounded sequences of record positions.
-/

namespace Isolation

open Finset Filter
open scoped Topology

def tri (k : ℕ) := k * (k + 1) / 2
def start (k : ℕ) := tri k + 2
def left (k : ℕ) := tri (k - 1) + 2
def scale (k : ℕ) := tri k + 1

private lemma tri_step (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring]
  omega

private lemma twice_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri_step]; nlinarith

private lemma tri_ge (k : ℕ) : k ≤ tri k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [tri_step]; omega

private lemma tri_mono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k => by rw [tri_step]; omega

private lemma shift (k : ℕ) (hk : 0 < k) : start k = left k + k := by
  obtain _ | k := k
  · omega
  simp only [start, left, Nat.add_sub_cancel, tri_step]
  omega

private lemma start_ge (k : ℕ) : k + 2 ≤ start k := Nat.add_le_add_right (tri_ge k) _

private lemma block (n : ℕ) (hn : 5 ≤ n) :
    ∃ k z : ℕ, 2 ≤ k ∧ z ≤ k ∧ n = start k + z := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨2, 0, le_rfl, by decide, rfl⟩
  | succ n _ ih =>
    obtain ⟨k, z, hk, hz, rfl⟩ := ih
    rcases Nat.eq_or_lt_of_le hz with e | lt
    · refine ⟨k + 1, 0, by omega, by omega, ?_⟩
      unfold start
      rw [tri_step]
      omega
    exact ⟨k, z + 1, hk, by omega, rfl⟩

/-- Two plus the number of ones strictly inside all previous gaps. -/
def prefixCount (F : ℕ → ℕ) (k : ℕ) := 2 + ∑ i ∈ range k, F i

/-- F(i) counts ones inside a gap of endpoint distance i. -/
structure Gaps (F : ℕ → ℕ) : Prop where
  zero : F 0 = 0
  one : F 1 = 0
  two : F 2 = 1
  three : F 3 = 2
  four : F 4 = 2
  split : ∀ k z : ℕ, 2 ≤ k → z ≤ k →
    F (start k + z) = prefixCount F k + F (k + z)

variable {F : ℕ → ℕ}

private lemma advance (F : ℕ → ℕ) (k : ℕ) :
    prefixCount F (k + 1) = prefixCount F k + F k := by
  simp [prefixCount, sum_range_succ, Nat.add_assoc]

private lemma indices (k : ℕ) : ∑ i ∈ range k, i = tri (k - 1) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp [tri]
    | succ k ih => rw [sum_range_succ, ih, tri_step]

theorem bounded (h : Gaps F) (n : ℕ) : F n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> simp [h.zero, h.one, h.two, h.three, h.four]
    obtain ⟨k, z, hk, hz, rfl⟩ := block n (by omega)
    rw [h.split _ _ hk hz]
    have big := start_ge k
    have ht : prefixCount F k ≤ left k := by
      unfold prefixCount left
      have hsum : ∑ i ∈ range k, F i ≤ ∑ i ∈ range k, i :=
        sum_le_sum fun i hi => ih i (by have := mem_range.mp hi; omega)
      rw [indices] at hsum
      omega
    have hs := shift k (by omega)
    have := ih (k + z) (by omega)
    omega

private lemma pref_le (h : Gaps F) (k : ℕ) : prefixCount F k ≤ left k := by
  unfold prefixCount left
  have hs : ∑ i ∈ range k, F i ≤ ∑ i ∈ range k, i :=
    sum_le_sum fun i _ => bounded h i
  rw [indices] at hs
  omega

private theorem whole (h : Gaps F) (j : ℕ) (hj : 2 ≤ j) :
    prefixCount F (start (j + 1)) + prefixCount F j =
      prefixCount F (start j) + (j + 1) * prefixCount F j + prefixCount F (2 * j + 1) := by
  have step (z : ℕ) (hz : z ≤ j + 1) :
      prefixCount F (start j + z) + prefixCount F j =
      prefixCount F (start j) + z * prefixCount F j + prefixCount F (j + z) := by
    induction z with
    | zero => simp
    | succ z ih =>
      specialize ih (by omega)
      rw [← Nat.add_assoc, advance, h.split _ _ hj (by omega), ← Nat.add_assoc j z,
        advance F (j + z), Nat.succ_mul]
      omega
  rw [show start (j + 1) = start j + (j + 1) by unfold start; rw [tri_step]; omega,
    show 2 * j + 1 = j + (j + 1) by omega]
  exact step _ le_rfl

/-! ## Finite certificate

Use 24-bit slots as a scratch table for the short prefix counts. The table
is generated within Lean. Correctness depends only on the checked local
identities, so it does not require trusting a choice of packing width.
-/

private def get (t i : ℕ) := (t >>> (24 * i)) % 16777216

private def put (t i x : ℕ) := t + (x <<< (24 * i))

private def extend (j : ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | r + 1, t =>
    let z := j - r
    let i := start j + z
    extend j r (put t (i + 1) (get t i + get t j + get t (j + z + 1) - get t (j + z)))

private def table : ℕ → ℕ
  | 0 => put (put (put (put (put 2 1 2) 2 2) 3 3) 4 5) 5 7
  | n + 1 => extend (n + 2) (n + 3) (table n)

private def small (i : ℕ) := get (table 69) i

private def checkTo (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && checkTo p n

private theorem passed {p : ℕ → Bool} {n : ℕ} (h : checkTo p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkTo, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with rfl | lt
    · exact h.1
    exact ih h.2 lt

private def shortCheck (j : ℕ) := checkTo (fun z =>
  decide (small (start j + z + 1) + small (j + z) =
    small (start j + z) + small j + small (j + z + 1))) (j + 1)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem checked_short : checkTo (fun i => shortCheck (i + 2)) 69 = true := by
  decide +kernel

set_option maxRecDepth 32000 in
private theorem small_base :
    small 0 = 2 ∧ small 1 = 2 ∧ small 2 = 2 ∧ small 3 = 3 ∧ small 4 = 5 ∧ small 5 = 7 := by
  decide +kernel

private lemma small_eq (h : Gaps F) (n : ℕ) (hn : n ≤ 2530) :
    small n = prefixCount F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n ≤ 5
    · obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅⟩ := small_base
      interval_cases n <;> simp [e₀, e₁, e₂, e₃, e₄, e₅, prefixCount, sum_range_succ,
        h.zero, h.one, h.two, h.three, h.four]
    obtain _ | n := n
    · omega
    obtain ⟨k, z, hk, hz, rfl⟩ := block n (by omega)
    have big := start_ge k
    have hstop : k < 71 := by
      by_contra! hge
      have : start 71 ≤ start k := Nat.add_le_add_right (tri_mono.monotone hge) _
      have : 2530 < start 71 := by decide
      omega
    have check : shortCheck k = true := by
      have hc := passed checked_short (show k - 2 < 69 by omega)
      rwa [Nat.sub_add_cancel hk] at hc
    have step := of_decide_eq_true (passed check (show z < k + 1 by omega))
    rw [ih (k + z) (by omega) (by omega), ih (start k + z) (by omega) (by omega),
      ih k (by omega) (by omega), ih (k + z + 1) (by omega) (by omega),
      advance F (k + z)] at step
    rw [advance, h.split _ _ hk hz]
    omega

/-- At block entrances a single recurrence replaces over 800000 individual checks. -/
private def entrance : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 7
  | n + 3 => entrance (n + 2) + (n + 2) * small (n + 2) + small (2 * (n + 2) + 1)

private theorem entrance_eq (h : Gaps F) (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 1265) :
    entrance j = prefixCount F (start j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    change 7 = prefixCount F 5
    simp [prefixCount, sum_range_succ, h.zero, h.one, h.two, h.three, h.four]
  | succ j hj ih =>
    have eq : entrance (j + 1) = entrance j + j * small j + small (2 * j + 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_comm 2 k]
      rfl
    rw [eq, ih (by omega), small_eq h j (by omega), small_eq h _ (by omega)]
    have big := whole h j hj
    rw [Nat.succ_mul] at big
    omega

private def highTest (j : ℕ) : Bool :=
  let u := start j
  let a := entrance j
  let p := small j
  decide (4 * 6020 * (left u + 2 * (u + j)) ≤ 4 * 10000 * a + scale 90000 ∧
    4 * 6020 * (left u + j * (u + j) + 2 * (u + j)) ≤
      4 * 10000 * (a + j * p) + scale 90000)

private def lowTest (j : ℕ) : Bool :=
  let u := start j
  let a := entrance j
  let p := small j
  decide (4 * (10000 * a + 3990 * (2 * (u + j))) ≤ 4 * 6010 * left u + scale 800000 ∧
    4 * (10000 * (a + j * (p + 2 * j)) + 3990 * (2 * (u + j))) ≤
      4 * 6010 * (left u + j * u) + scale 800000)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem high_cert : checkTo (fun i => highTest (i + 2)) 422 = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem low_cert : checkTo (fun i => lowTest (i + 2)) 1263 = true := by
  decide +kernel

private theorem between {a b c d j z : ℕ}
    (h₀ : a ≤ b) (h₁ : a + j * c ≤ b + j * d) (hz : z ≤ j) : a + z * c ≤ b + z * d := by
  rcases le_total c d with le | ge
  · exact Nat.add_le_add h₀ (Nat.mul_le_mul_left _ le)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ge
  rw [Nat.mul_add] at h₁ ⊢
  have := Nat.mul_le_mul_right q hz
  omega

private theorem bounds (h : Gaps F) {j z : ℕ} (hj : 2 ≤ j) (hz : z ≤ j) :
    let u := start j
    let k := u + z
    prefixCount F u + z * prefixCount F j ≤ prefixCount F k ∧
    prefixCount F k ≤ prefixCount F u + z * (prefixCount F j + 2 * j) ∧
    left u + z * u ≤ left k ∧ left k ≤ left u + z * (u + j) := by
  dsimp only
  induction z with
  | zero => simp
  | succ z ih =>
    obtain ⟨a, b, c, d⟩ := ih (by omega)
    have hl : left (start j + z + 1) = left (start j + z) + (start j + z) := by
      have := start_ge j
      unfold left
      rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel (show 1 ≤ start j + z by omega),
        tri_step, Nat.sub_add_cancel (show 1 ≤ start j + z by omega)]
      omega
    have le := bounded h (j + z)
    rw [← Nat.add_assoc, advance, h.split _ _ hj (by omega), hl]
    simp only [Nat.succ_mul z]
    omega

private theorem high_prefix (h : Gaps F) (k : ℕ) (hk : k ≤ 90000) :
    4 * 6020 * (left k + 2 * k) ≤ 4 * 10000 * prefixCount F k + scale 90000 := by
  by_cases sm : k < 5
  · have le := tri_mono.monotone (show k - 1 ≤ 4 by omega)
    have : scale 90000 = 4050045001 := by decide
    have : tri 4 = 10 := rfl
    unfold left
    omega
  obtain ⟨j, z, hj, hz, rfl⟩ := block k (by omega)
  have lim : j < 424 := by
    by_contra! ge
    have := tri_mono.monotone ge
    have : 90000 < tri 424 := by decide
    unfold start at hk
    omega
  have ok := passed high_cert (show j - 2 < 422 by omega)
  rw [Nat.sub_add_cancel hj, highTest, decide_eq_true_eq, entrance_eq h j hj (by omega),
    small_eq h j (by omega)] at ok
  let u := start j
  have line : 4 * 6020 * (left u + 2 * (u + j)) + z * (4 * 6020 * (u + j)) ≤
      4 * 10000 * prefixCount F u + scale 90000 + z * (4 * 10000 * prefixCount F j) := by
    apply between ok.1 _ hz
    unfold u
    nlinarith only [ok.2]
  obtain ⟨a, _, _, d⟩ := bounds h hj hz
  unfold u at line
  nlinarith only [line, a, d, hz]

private theorem low_prefix (h : Gaps F) (k : ℕ) (hk : k ≤ 800000) :
    4 * (10000 * prefixCount F k + 3990 * (2 * k)) ≤ 4 * 6010 * left k + scale 800000 := by
  by_cases sm : k < 5
  · have le := tri_mono.monotone (show k - 1 ≤ 4 by omega)
    have t := pref_le h k
    have : scale 800000 = 320000400001 := by decide
    have : tri 4 = 10 := rfl
    unfold left at *
    omega
  obtain ⟨j, z, hj, hz, rfl⟩ := block k (by omega)
  have lim : j < 1265 := by
    by_contra! ge
    have := tri_mono.monotone ge
    have : 800000 < tri 1265 := by decide
    unfold start at hk
    omega
  have ok := passed low_cert (show j - 2 < 1263 by omega)
  rw [Nat.sub_add_cancel hj, lowTest, decide_eq_true_eq, entrance_eq h j hj (by omega),
    small_eq h j (by omega)] at ok
  let u := start j
  have line : 4 * (10000 * prefixCount F u + 3990 * (2 * (u + j))) +
        z * (4 * 10000 * (prefixCount F j + 2 * j)) ≤
      4 * 6010 * left u + scale 800000 + z * (4 * 6010 * u) := by
    apply between ok.1 _ hz
    unfold u
    nlinarith only [ok.2]
  obtain ⟨_, b, c, _⟩ := bounds h hj hz
  unfold u at line
  nlinarith only [line, b, c, hz]

/-! ## Propagation under repeated triangular scaling -/

/-- Two orientations of the error, for upper and lower bounds. -/
private def dev (F : ℕ → ℕ) (a b : ℤ) (n : ℕ) : ℤ := a * F n + b * n

private structure Stage (d : ℕ → ℤ) (q : ℤ) (X : ℕ) : Prop where
  pos : 1 ≤ q
  size : 1000000 * q ≤ X
  bound : ∀ n ≤ X, 4 * q * d n ≤ (8 * q - 8) * n + X

private def high (F : ℕ → ℕ) := dev F (-10000) 6020
private def low (F : ℕ → ℕ) := dev F 10000 (-6010)

private theorem block_cap {n X k z : ℕ}
    (hn : n ≤ scale X) (he : n = start k + z) : k ≤ X := by
  unfold scale at hn
  unfold start at he
  exact tri_mono.le_iff_le.mp (by omega)

private theorem high_seed (h : Gaps F) : Stage (high F) 1 (scale 90000) := by
  refine ⟨le_rfl, by decide, fun n hn => ?_⟩
  unfold high dev
  by_cases sm : n < 5
  · have : scale 90000 = 4050045001 := by decide
    omega
  obtain ⟨k, z, hk, hz, he⟩ := block n (by omega)
  have t := high_prefix h k (block_cap hn he)
  rw [he, h.split k z hk hz, shift k (by omega)]
  omega

private theorem low_seed (h : Gaps F) : Stage (low F) 1 (scale 800000) := by
  refine ⟨le_rfl, by decide, fun n hn => ?_⟩
  unfold low dev
  by_cases sm : n < 5
  · have : scale 800000 = 320000400001 := by decide
    have := bounded h n
    omega
  obtain ⟨k, z, hk, hz, he⟩ := block n (by omega)
  have t := low_prefix h k (block_cap hn he)
  have := bounded h (k + z)
  rw [he, h.split k z hk hz, shift k (by omega)]
  omega

private lemma sum_dev (F : ℕ → ℕ) (a b : ℤ) (k : ℕ) :
    ∑ i ∈ range k, dev F a b i =
      a * (↑(∑ i ∈ range k, F i) : ℤ) + b * tri (k - 1) := by
  rw [← indices]
  simp only [dev, sum_add_distrib, ← mul_sum, Nat.cast_sum]

private lemma dev_step (h : Gaps F) {a b : ℤ} (hb : b ≤ 10000)
    (hab : a + b ≤ 10000) {k z : ℕ} (hk : 2 ≤ k) (hz : z ≤ k) :
    dev F a b (start k + z) ≤ (∑ i ∈ range k, dev F a b i) + 20000 * (k + 1) := by
  have ht : a * (F (k + z) : ℤ) + b * (↑(k + z : ℕ) : ℤ) ≤ 10000 * (↑(k + z : ℕ) : ℤ) := by
    have le : (F (k + z) : ℤ) ≤ ↑(k + z : ℕ) := by exact_mod_cast bounded h (k + z)
    rcases le_total a 0 with neg | pos
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg neg (Int.natCast_nonneg (F (k + z))),
        mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg (k + z))]
    · linarith [mul_le_mul_of_nonneg_left le pos,
        mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg (k + z))]
  rw [sum_dev, dev, h.split k z hk hz, shift k (by omega)]
  unfold prefixCount left
  push_cast at ht ⊢
  have hz' : (z : ℤ) ≤ k := by exact_mod_cast hz
  linarith

private lemma tri_cast (k : ℕ) :
    2 * (tri k : ℤ) = k * ((k : ℤ) + 1) := by exact_mod_cast twice_tri k

variable {d : ℕ → ℤ} {X : ℕ} {q : ℤ}

private lemma Stage.sum (s : Stage d q X) {k : ℕ} (hk : k ≤ X + 1) :
    4 * q * (∑ i ∈ range k, d i) ≤ (8 * q - 8) * tri (k - 1) + k * X := by
  have hs := sum_le_sum (s := range k) (fun i hi => s.bound i (by
    have := mem_range.mp hi
    omega))
  rw [← indices]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_sum] at hs ⊢
  exact hs

private lemma square_bound (s : Stage d q X) {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℤ) * X + 160000 * q * (k + 1) ≤ 8 * (tri k : ℤ) + scale X := by
  have hh : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have big := mul_le_mul_of_nonneg_right s.size (Int.natCast_nonneg k)
  have pos := mul_nonneg (show 0 ≤ q by have := s.pos; omega)
    (show 0 ≤ (k : ℤ) - 1 by omega)
  unfold scale
  push_cast
  linarith only [big, pos, tri_cast k, tri_cast X, sq_nonneg ((X : ℤ) - 2 * k),
    sq_nonneg ((X : ℤ) - 3 * k), sq_nonneg (k : ℤ), mul_nonneg
      (show 0 ≤ q by have := s.pos; omega) (Int.natCast_nonneg k),
    Int.natCast_nonneg k, Int.natCast_nonneg X]

private lemma grows (s : Stage d q X) : 2 * (X : ℤ) ≤ scale X := by
  have sz := s.size
  have pos := s.pos
  unfold scale
  push_cast
  nlinarith [tri_cast X]

private theorem Stage.next {a b : ℤ} (s : Stage (dev F a b) q X) (h : Gaps F)
    (hb : b ≤ 10000) (hab : a + b ≤ 10000) :
    Stage (dev F a b) (2 * q) (scale X) := by
  have sz := s.size
  have pos := s.pos
  have growth := grows s
  refine ⟨by omega, by omega, fun n hn => ?_⟩
  by_cases sm : n < 5
  · linarith [s.bound n (by omega), Int.natCast_nonneg n]
  obtain ⟨k, z, hk, hz, he⟩ := block n (by omega)
  have hsum := s.sum (k := k) (by have := block_cap hn he; omega)
  have step := mul_le_mul_of_nonneg_left (dev_step h hb hab hk hz)
    (show 0 ≤ 8 * q by omega)
  have extra : (tri (k - 1) : ℤ) ≤ n := by
    have := shift k (by omega)
    unfold left at this
    omega
  have ht : (tri k : ℤ) ≤ n := by unfold start at he; omega
  have m := mul_le_mul_of_nonneg_left extra (show 0 ≤ 8 * q - 8 by omega)
  rw [← he] at step
  linarith only [step, hsum, square_bound s hk, ht, m]

private theorem repeatedly {a b : ℤ} (s : Stage (dev F a b) 1 X) (h : Gaps F)
    (hb : b ≤ 10000) (hab : a + b ≤ 10000) (N : ℕ) :
    ∃ Y > N, 1000000 ≤ Y ∧
      a * (↑(∑ i ∈ range (Y + 1), F i) : ℤ) + b * tri Y ≤ 2 * (tri Y : ℤ) := by
  have grow (j : ℕ) : ∃ (q : ℤ) (Y : ℕ), j < Y ∧ Stage (dev F a b) q Y := by
    induction j with
    | zero => exact ⟨1, X, by have := s.size; omega, s⟩
    | succ j ih =>
      obtain ⟨q, Y, hy, t⟩ := ih
      refine ⟨2 * q, scale Y, ?_, t.next h hb hab⟩
      have := grows t
      omega
  obtain ⟨q, Y, hy, t⟩ := grow N
  have pos := t.pos
  refine ⟨Y, hy, by have := t.size; omega, ?_⟩
  have hs := t.sum (le_refl (Y + 1))
  rw [sum_dev, Nat.add_sub_cancel] at hs
  rw [Nat.cast_add, Nat.cast_one] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 4 * q by omega)
  linarith only [hs, tri_cast Y, Int.natCast_nonneg (tri Y)]

/-- At the first occurrence of Y+1 the initial 1 and the interiors of
the first Y gaps account for exactly this many ones. -/
def ones (F : ℕ → ℕ) (Y : ℕ) := 1 + ∑ i ∈ range (Y + 1), F i

theorem large (h : Gaps F) (N : ℕ) :
    ∃ Y > N, 6018 * scale Y ≤ 10000 * ones F Y := by
  obtain ⟨Y, hy, _, upper⟩ := repeatedly (high_seed h) h (by decide) (by decide) N
  refine ⟨Y, hy, ?_⟩
  unfold ones scale
  omega

theorem small_ratio (h : Gaps F) (N : ℕ) :
    ∃ Y > N, 10000 * ones F Y ≤ 6013 * scale Y := by
  obtain ⟨Y, hy, big, upper⟩ := repeatedly (low_seed h) h (by decide) (by decide) N
  refine ⟨Y, hy, ?_⟩
  unfold ones scale
  have := tri_ge Y
  omega

/-- Applies to any prefix-count function agreeing at the triangular record positions. -/
theorem no_density (h : Gaps F) (count : ℕ → ℕ)
    (records : ∀ Y, count (scale Y) = ones F Y) (t : ℝ) :
    ¬ Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 t) := by
  intro ht
  have hg (Y : ℕ) : Y < scale Y := Nat.lt_succ_of_le (tri_ge Y)
  rcases le_total t (6015 / 10000) with le | ge
  · obtain ⟨N, hn⟩ := eventually_atTop.mp (ht.eventually
      (gt_mem_nhds (show t < 6018 / 10000 by linarith)))
    obtain ⟨Y, hy, hY⟩ := large h N
    rw [← records] at hY
    have pos : (0 : ℝ) < scale Y := by exact_mod_cast Nat.zero_lt_of_lt (hg Y)
    have a := (div_lt_div_iff₀ pos (by norm_num)).mp (hn (scale Y) (hy.trans (hg Y)).le)
    have b : 6018 * (scale Y : ℝ) ≤ 10000 * (count (scale Y) : ℝ) := by exact_mod_cast hY
    linarith
  · obtain ⟨N, hn⟩ := eventually_atTop.mp (ht.eventually
      (lt_mem_nhds (show 6013 / 10000 < t by linarith)))
    obtain ⟨Y, hy, hY⟩ := small_ratio h N
    rw [← records] at hY
    have pos : (0 : ℝ) < scale Y := by exact_mod_cast Nat.zero_lt_of_lt (hg Y)
    have a := (div_lt_div_iff₀ (by norm_num) pos).mp (hn (scale Y) (hy.trans (hg Y)).le)
    have b : 10000 * (count (scale Y) : ℝ) ≤ 6013 * (scale Y : ℝ) := by exact_mod_cast hY
    linarith

/-! ## The concrete recursive words -/

private theorem cutoff (n : ℕ) : ∃ k, n < start (k + 1) :=
  ⟨n, by have := start_ge (n + 1); omega⟩

private def index (n : ℕ) := Nat.find (cutoff n)

private lemma index_eq (k z : ℕ) (hz : z ≤ k) : index (start k + z) = k := by
  apply (Nat.find_eq_iff _).mpr
  constructor
  · unfold start
    rw [tri_step]
    omega
  intro i hi
  have le := tri_mono.monotone (show i + 1 ≤ k by omega)
  unfold start
  omega

private lemma smaller {n : ℕ} (hn : 5 ≤ n) :
    left (index n) < n ∧ n - left (index n) < n := by
  obtain ⟨k, z, hk, hz, rfl⟩ := block n hn
  rw [index_eq k z hz]
  have hs := shift k (by omega)
  unfold left at *
  omega

/-- Untch's gap algorithm, with the first four distances explicit. -/
def gap (n : ℕ) : List ℕ :=
  if _h : 5 ≤ n then
    let L := left (index n)
    let R := n - L
    gap L ++ min L R :: gap R
  else match n with
    | 2 => [1]
    | 3 => [1, 1]
    | 4 => [1, 2, 1]
    | _ => []
termination_by n
decreasing_by all_goals first | exact (smaller _h).1 | exact (smaller _h).2

theorem gap_split (k z : ℕ) (hk : 2 ≤ k) (hz : z ≤ k) :
    gap (start k + z) =
      gap (left k) ++ min (left k) (k + z) :: gap (k + z) := by
  have big : 5 ≤ start k + z := by
    have he : tri 2 = 3 := rfl
    have := tri_mono.monotone hk
    unfold start
    omega
  rw [gap, dif_pos big, index_eq k z hz]
  dsimp only
  have hs := shift k (by omega)
  rw [show start k + z - left k = k + z by omega]

theorem gap_length (n : ℕ) : (gap n).length = n - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < 5
    · interval_cases n <;> rw [gap] <;> rfl
    obtain ⟨k, z, hk, hz, rfl⟩ := block n (by omega)
    have big := start_ge k
    have hs := shift k (by omega)
    have hl : 2 ≤ left k := by unfold left; omega
    rw [gap_split k z hk hz, List.length_append, List.length_cons,
      ih (left k) (by omega), ih (k + z) (by omega)]
    omega

def gapCount (n : ℕ) : ℕ := (gap n).count 1

private theorem counts_split (k z : ℕ) (hk : 2 ≤ k) (hz : z ≤ k) :
    gapCount (start k + z) = gapCount (left k) + gapCount (k + z) := by
  have e : min (left k) (k + z) ≠ 1 := by unfold left; omega
  simp [gapCount, gap_split k z hk hz, e]

private theorem start_count (k : ℕ) (hk : 2 ≤ k) :
    gapCount (left k) = prefixCount gapCount k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have eq : left 2 = 3 := rfl
    rw [eq]
    have v₀ : gapCount 0 = 0 := by rw [gapCount, gap]; rfl
    have v₁ : gapCount 1 = 0 := by rw [gapCount, gap]; rfl
    have v₃ : gapCount 3 = 2 := by rw [gapCount, gap]; rfl
    simp [prefixCount, sum_range_succ, v₀, v₁, v₃]
  | succ k hk ih =>
    rw [show left (k + 1) = start k by rfl, advance, ← ih]
    exact counts_split k 0 hk (by omega)

theorem gap_law : Gaps gapCount := by
  constructor
  · rw [gapCount, gap]; rfl
  · rw [gapCount, gap]; rfl
  · rw [gapCount, gap]; rfl
  · rw [gapCount, gap]; rfl
  · rw [gapCount, gap]; rfl
  intro k z hk hz
  rw [counts_split k z hk hz, start_count k hk]

/-- Finite words ending at the first copy of the record Y+1. -/
def through : ℕ → List ℕ
  | 0 => [1]
  | Y + 1 => through Y ++ gap (Y + 1) ++ [Y + 2]

theorem through_length (Y : ℕ) : (through Y).length = scale Y := by
  induction Y with
  | zero => rfl
  | succ Y ih =>
    simp only [through, List.length_append, gap_length, ih, List.length_singleton]
    unfold scale
    rw [tri_step]
    omega

theorem through_count (Y : ℕ) : (through Y).count 1 = ones gapCount Y := by
  induction Y with
  | zero => simp [through, ones, gap_law.zero]
  | succ Y ih =>
    rw [through, List.count_append, List.count_append, ih]
    unfold ones
    rw [sum_range_succ (n := Y + 1)]
    simp [gapCount, Nat.add_assoc]

theorem nested {Y m : ℕ} (hm : Y ≤ m) :
    (through m).take (scale Y) = through Y := by
  induction m, hm using Nat.le_induction with
  | base => exact List.take_of_length_le (through_length Y).le
  | succ m hm ih =>
    have le : scale Y ≤ (through m).length := by
      rw [through_length]
      exact Nat.add_le_add_right (tri_mono.monotone hm) _
    rw [through, List.append_assoc, List.take_append_of_le_length le, ih]

/-- The first n letters, truncating a sufficiently long word. -/
def first (n : ℕ) := (through n).take n

/-- No limiting frequency along the actual words from the entry's algorithm. -/
theorem no_limit (t : ℝ) :
    ¬ Tendsto (fun n : ℕ => (((first n).count 1 : ℕ) : ℝ) / n) atTop (𝓝 t) := by
  apply no_density gap_law (fun n => (first n).count 1)
  intro Y
  have le : Y ≤ scale Y := (tri_ge Y).trans (Nat.le_succ _)
  rw [first, nested le, through_count]

end Isolation
