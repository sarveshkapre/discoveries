import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # No density for the prefix word A094186

The word begins 01. Append its first letter, then its first two letters,
then its first three, and so on. A finite certificate for two signed
discrepancies propagates to unbounded indices by a quadratic inequality.
-/

namespace PrefixWord

open Finset Filter
open scoped Topology

/-- End of the k-th appended block. Block zero is the initial 01. -/
def stop : ℕ → ℕ
  | 0 => 2
  | k+1 => stop k + (k+1)

theorem stop_strict : StrictMono stop :=
  strictMono_nat_of_lt_succ fun k => by rw [stop]; omega

theorem stop_two (k : ℕ) : 2 ≤ stop k := stop_strict.monotone (Nat.zero_le k)

theorem twice_stop (k : ℕ) : 2 * stop k = k*(k+1) + 4 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stop]; nlinarith

/-- Last completed block after n letters, defaulting to zero before 01. -/
private def block : ℕ → ℕ
  | 0 => 0
  | n+1 => if n+1 < stop (block n + 1) then block n else block n + 1

private lemma block_range (n : ℕ) :
    (2 ≤ n → stop (block n) ≤ n) ∧ n < stop (block n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [block]
    split
    next h =>
      refine ⟨fun hn => ?_, h⟩
      by_cases g : 2 ≤ n
      · exact (ih.1 g).trans (by omega)
      have : n = 1 := by omega
      subst n
      decide
    next h =>
      exact ⟨fun _ => by omega, lt_of_le_of_lt
        (by omega : n+1 ≤ stop (block n + 1)) (stop_strict (Nat.lt_succ_self _))⟩

private theorem split_index {n v : ℕ} (hn : 2 ≤ n) (hv : n ≤ stop v) :
    ∃ k r, k ≤ v ∧ r ≤ k ∧ n = stop k + r := by
  obtain ⟨a,b⟩ := block_range n
  specialize a hn
  rw [stop] at b
  exact ⟨block n, n - stop (block n), stop_strict.le_iff_le.mp (a.trans hv),
    by omega, by omega⟩

private def readBit : ℕ → ℕ → ℤ
  | 0, n => if n = 2 then 1 else 0
  | f+1, n => if n ≤ 2 then (if n = 2 then 1 else 0)
              else readBit f (n - stop (block (n-1)))

/-- Read a letter by tracing it back to the initial pair. -/
def bit (n : ℕ) := readBit n n

private lemma sufficient {n f : ℕ} (h : n ≤ f) : readBit f n = bit n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => cases f <;> rfl
    | succ n =>
      cases f with
      | zero => omega
      | succ f =>
        unfold bit
        rw [readBit, readBit]
        split
        · rfl
        have b : n+1 - stop (block (n+1-1)) < n+1 := by
          have := stop_two (block (n+1-1))
          omega
        exact (ih _ b (by omega : n+1 - stop (block (n+1-1)) ≤ f)).trans
          (ih _ b (by omega : n+1 - stop (block (n+1-1)) ≤ n)).symm

theorem start : bit 1 = 0 ∧ bit 2 = 1 := by decide

theorem copy (k i : ℕ) (hi : 1 ≤ i) (h : i ≤ k+1) : bit (stop k+i) = bit i := by
  let n := stop k+i-1
  have s : stop k ≤ n := by unfold n; omega
  have t : n < stop (k+1) := by unfold n; rw [stop]; omega
  obtain ⟨a,b⟩ := block_range n
  specialize a ((stop_two _).trans s)
  have e : block n = k := le_antisymm
    (Nat.le_of_lt_succ (stop_strict.lt_iff_lt.mp (a.trans_lt t)))
    (Nat.le_of_lt_succ (stop_strict.lt_iff_lt.mp (s.trans_lt b)))
  have u : n+1 = stop k+i := by unfold n; omega
  have big := stop_two k
  change readBit (stop k+i) (stop k+i) = _
  rw [← u, readBit, if_neg (by omega), Nat.add_sub_cancel, e, u, Nat.add_sub_cancel_left]
  exact sufficient (by omega)

/-- One-based partial sums, with the empty sum at zero. -/
def totals (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => totals f n + f (n+1)

lemma totals_eq (f : ℕ → ℤ) (n : ℕ) :
    totals f n = ∑ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp [totals]
  | succ n ih => rw [totals, ih, sum_range_succ]

/-- Signed deviation, so one calculation treats high and low means. -/
def dev (a b : ℤ) (n : ℕ) := a * totals bit n + b * n

private lemma total_copy (k r : ℕ) (hr : r ≤ k+1) :
    totals bit (stop k+r) = totals bit (stop k) + totals bit r := by
  induction r with
  | zero => simp [totals]
  | succ r ih =>
    rw [← add_assoc, totals, totals, ih (by omega), add_assoc (stop k),
      copy _ _ (by omega) hr, add_assoc]

variable {d : ℕ → ℤ}

private def Replicates (d : ℕ → ℤ) : Prop :=
  d 0 = 0 ∧ ∀ k r : ℕ, r ≤ k+1 → d (stop k+r) = d (stop k) + d r

private lemma dev_copies (a b : ℤ) : Replicates (dev a b) := by
  refine ⟨by simp [dev,totals], fun k r hr => ?_⟩
  unfold dev
  rw [total_copy k r hr]
  push_cast
  ring

private lemma Replicates.at_stop (h : Replicates d) (k : ℕ) :
    d (stop k) = d 2 + totals d k := by
  induction k with
  | zero => simp [totals, stop]
  | succ k ih => rw [stop, h.2 k _ le_rfl, ih, totals, add_assoc]

private lemma Replicates.inside (h : Replicates d) (k r : ℕ) (hr : r ≤ k+1) :
    totals d (stop k+r) = totals d (stop k) + r*d (stop k) + totals d r := by
  induction r with
  | zero => simp [totals]
  | succ r ih =>
    rw [← add_assoc, totals, totals, ih (by omega), add_assoc (stop k), h.2 k _ hr]
    push_cast
    ring

/-- Evaluate the sum of deviations through block k without unfolding
the word through its full triangular length. -/
private def accumulated (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => totals d 2
  | k+1 => accumulated d k + (k+1 : ℤ) * (d 2 + totals d k) + totals d (k+1)

private lemma Replicates.acc (h : Replicates d) (k : ℕ) :
    totals d (stop k) = accumulated d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stop, h.inside k _ le_rfl, ih, h.at_stop, accumulated]
    push_cast
    rfl

/-- All linear extremes on the small blocks are checked at the two ends. -/
private def Seed (d : ℕ → ℤ) (m : ℕ) (u v : ℤ) : Prop :=
  ∀ i : Fin (m+1),
    d i.val ≤ u ∧ totals d i.val ≤ u ∧ accumulated d i.val ≤ v ∧
      accumulated d i.val + i.val * (d 2 + totals d i.val) ≤ v

set_option maxHeartbeats 1500000 in
private theorem low_seed : Seed (dev 1000 (-350)) 35 2000 80000 := by
  unfold Seed
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem high_seed : Seed (dev (-1000) 362) 110 10000 8000000 := by
  unfold Seed
  decide +kernel

private lemma seed_bound {m : ℕ} {u v : ℤ}
    (h : Replicates d) (s : Seed d m u v) (h₁ : d 1 ≤ 1000) (h₂ : d 2 ≤ 1000)
    (hu : 1000 ≤ u) (hv : 1000 ≤ v)
    (room : 2*(2000 + 3*u + v) ≤ (stop (stop m) : ℤ)) :
    ∀ n ≤ stop (stop m), 2*d n ≤ (stop (stop m) : ℤ) := by
  have base (j : ℕ) (hj : j ≤ stop m) :
      d j ≤ 1000 + 2*u ∧ totals d j ≤ v + u := by
    rcases lt_or_ge j 2 with a | a
    · have c : j = 0 ∨ j = 1 := by omega
      rcases c with rfl | rfl <;> simp only [totals, h.1, zero_add] <;> omega
    obtain ⟨k,r,hk,hr,rfl⟩ := split_index a hj
    obtain ⟨_,b,c,e⟩ := s ⟨k,by omega⟩
    obtain ⟨f,g,_,_⟩ := s ⟨r,by omega⟩
    change totals d k ≤ u at b
    change d r ≤ u at f
    change totals d r ≤ u at g
    have l : accumulated d k + r * (d 2 + totals d k) ≤ v := by
      rcases le_total 0 (d 2 + totals d k) with pos | neg
      · exact (add_le_add_right (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hr) pos) _).trans e
      · exact (add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg)).trans c
    rw [h.2 k r (by omega), h.inside k r (by omega), h.acc, h.at_stop]
    constructor <;> omega
  intro n hn
  rcases lt_or_ge n 2 with a | a
  · have c : n = 0 ∨ n = 1 := by omega
    rcases c with rfl | rfl
    · rw [h.1]; omega
    · omega
  obtain ⟨k,r,hk,hr,rfl⟩ := split_index a hn
  rw [h.2 k r (by omega), h.at_stop]
  have b := (base k hk).2
  have c := (base r (hr.trans hk)).1
  omega

/-! ## Propagation -/

/-- The slope allowance tends to 3. Only the intercept depends on the
largest index covered by this stage. -/
private structure Stage (d : ℕ → ℤ) (m : ℤ) (v : ℕ) : Prop where
  pos : 1 ≤ m
  size : 4000*m ≤ v
  bound : ∀ n ≤ v, 2*m*d n ≤ (6*m-6)*n + v

private lemma stop_int (k : ℕ) :
    2 * (stop k : ℤ) = k*((k : ℤ)+1) + 4 := by exact_mod_cast twice_stop k

private lemma quadratic {v : ℕ} (hv : (15 : ℤ) ≤ v) (k : ℕ) :
    (2*(k : ℤ)+3)*v ≤ 6*(stop k : ℤ) + stop v := by
  nlinarith [sq_nonneg (3*(k : ℤ)-v), stop_int k, stop_int v,
    Int.natCast_nonneg k, mul_nonneg (Int.natCast_nonneg v) (sub_nonneg.mpr hv)]

private lemma Stage.sum {m : ℤ} {v : ℕ} (s : Stage d m v) {k : ℕ} (hk : k ≤ v) :
    2*m*totals d k ≤ (6*m-6)*(stop k - 2 : ℤ) + k*v := by
  induction k with
  | zero => simp [totals, stop]
  | succ k ih =>
    have step := s.bound _ hk
    specialize ih (by omega)
    rw [totals, stop]
    push_cast at step ⊢
    linarith

private lemma Stage.next {m : ℤ} {v : ℕ} (s : Stage d m v)
    (h : Replicates d) (h₁ : d 1 ≤ 1000) (h₂ : d 2 ≤ 1000) :
    Stage d (2*m) (stop v) := by
  have pos := s.pos
  have size := s.size
  have big : 2*(v : ℤ) ≤ stop v := by nlinarith [stop_int v]
  refine ⟨by omega, by omega, fun n hn => ?_⟩
  rcases lt_or_ge n 2 with a | a
  · have c : n = 0 ∨ n = 1 := by omega
    rcases c with rfl | rfl
    · simp [h.1]
    · push_cast
      nlinarith
  obtain ⟨k,r,hk,hr,rfl⟩ := split_index a hn
  rw [h.2 k r (by omega), h.at_stop]
  push_cast
  have z := quadratic (v := v) (by omega) k
  have t := s.sum hk
  have u := s.bound r (hr.trans hk)
  have b : 4*m*d 2 ≤ v := by nlinarith
  linarith [Int.natCast_nonneg r]

private theorem propagate {v : ℕ} (s : Stage d 1 v) (h : Replicates d)
    (h₁ : d 1 ≤ 1000) (h₂ : d 2 ≤ 1000) (N : ℕ) : ∃ n > N, d n ≤ 3*n := by
  have grow (j : ℕ) : ∃ (m : ℤ) (w : ℕ), j < w ∧ Stage d m w := by
    induction j with
    | zero => exact ⟨1,v,by have := s.size; omega,s⟩
    | succ j ih =>
      obtain ⟨m,w,lt,a⟩ := ih
      refine ⟨2*m,stop w,?_,a.next h h₁ h₂⟩
      have sz := a.size
      have pos := a.pos
      have : 2*(w : ℤ) ≤ stop w := by nlinarith [stop_int w]
      omega
  obtain ⟨m,w,lt,a⟩ := grow N
  refine ⟨w,lt,?_⟩
  by_contra! gt
  have pos := a.pos
  nlinarith [a.bound w le_rfl, Int.natCast_nonneg w]

/-- Arbitrarily far out, a prefix with at most 35.3% ones. -/
theorem low (N : ℕ) : ∃ n > N, 1000 * totals bit n ≤ 353*n := by
  have h := dev_copies 1000 (-350)
  have a : dev 1000 (-350) 1 ≤ 1000 := by decide
  have b : dev 1000 (-350) 2 ≤ 1000 := by decide
  have s : Stage (dev 1000 (-350)) 1 (stop (stop 35)) := by
    refine ⟨by decide, by decide +kernel, ?_⟩
    simpa using seed_bound h low_seed a b (by decide) (by decide) (by decide +kernel)
  obtain ⟨n,gt,hn⟩ := propagate s h a b N
  unfold dev at hn
  exact ⟨n,gt,by linarith⟩

/-- Arbitrarily far out, a prefix with at least 35.9% ones. -/
theorem high (N : ℕ) : ∃ n > N, 359*n ≤ 1000 * totals bit n := by
  have h := dev_copies (-1000) 362
  have a : dev (-1000) 362 1 ≤ 1000 := by decide
  have b : dev (-1000) 362 2 ≤ 1000 := by decide
  have s : Stage (dev (-1000) 362) 1 (stop (stop 110)) := by
    refine ⟨by decide, by decide +kernel, ?_⟩
    simpa using seed_bound h high_seed a b (by decide) (by decide) (by decide +kernel)
  obtain ⟨n,gt,hn⟩ := propagate s h a b N
  unfold dev at hn
  exact ⟨n,gt,by linarith⟩

/-- Cloitre's limiting average does not exist. -/
theorem no_density (t : ℝ) :
    ¬ Tendsto (fun n : ℕ => (↑(∑ j ∈ range n, bit (j+1)) : ℝ) / n) atTop (𝓝 t) := by
  simp_rw [← totals_eq]
  intro ht
  rcases le_total t (356/1000) with le | ge
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
      (show t < 359/1000 by linarith)))
    obtain ⟨n,hn,h⟩ := high N
    have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have a := (div_lt_div_iff₀ pos (by norm_num)).mp (hN n hn.le)
    have b : 359*(n : ℝ) ≤ 1000*totals bit n := by exact_mod_cast h
    linarith
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds
      (show 353/1000 < t by linarith)))
    obtain ⟨n,hn,h⟩ := low N
    have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have a := (div_lt_div_iff₀ (by norm_num) pos).mp (hN n hn.le)
    have b : 1000*(totals bit n : ℝ) ≤ 353*n := by exact_mod_cast h
    linarith

end PrefixWord
