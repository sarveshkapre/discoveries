module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Optimal vote totals for balanced districts

[OEIS A380377](https://oeis.org/A380377) asks for a limit as the electorate grows.
We optimize over actual lists of districts, allow tied districts, and construct
a winning list with a surplus bounded by a fourth root beyond the main correction.
-/

open Filter Topology

namespace BalancedVote

/-- A district records its size and the votes received by the designated party. -/
structure District where
  size : ℕ
  votes : ℕ

def score (x : District) : ℤ :=
  if x.size < 2 * x.votes then 1 else if 2 * x.votes < x.size then -1 else 0

def admissible (d : ℕ) (x : District) : Prop :=
  d ≤ x.size ∧ x.size ≤ d + 1 ∧ x.votes ≤ x.size

/-- All districts are nonempty. The sum of the scores is wins minus losses. -/
def feasible (n v : ℕ) : Prop :=
  ∃ (d : ℕ) (xs : List District), 1 ≤ d ∧ (∀ x ∈ xs, admissible d x) ∧
    (xs.map District.size).sum = n ∧ (xs.map District.votes).sum = v ∧
    0 < (xs.map score).sum

noncomputable def a (n : ℕ) : ℕ := sInf {v | feasible n v}

theorem attained {n : ℕ} (hn : 0 < n) : feasible n (a n) := by
  apply Nat.sInf_mem (s := {v | feasible n v})
  refine ⟨n, n, [⟨n, n⟩], hn, ?_⟩
  simp [admissible, score, show n < 2 * n by omega]

private theorem local_bound {d : ℕ} (hd : 1 ≤ d) (x : District) (hx : admissible d x) :
    1 + (2 * (d : ℤ) + 3) * score x ≤ 8 * (x.votes : ℤ) - 2 * x.size := by
  unfold admissible at hx
  unfold score
  split_ifs <;> simp <;> omega

private theorem aggregate {d : ℕ} (hd : 1 ≤ d) (xs : List District)
    (hx : ∀ x ∈ xs, admissible d x) :
    (xs.map District.size).sum ≤ xs.length * (d + 1) ∧
    (xs.length : ℤ) + (2 * (d : ℤ) + 3) * (xs.map score).sum ≤
      8 * ((xs.map District.votes).sum : ℤ) - 2 * (xs.map District.size).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    obtain ⟨hp, hs⟩ := ih hx.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, Nat.add_mul, one_mul]
    have hsize := hx.1.2.1
    exact ⟨by omega, by linarith [local_bound hd x hx.1]⟩

theorem lower {n : ℕ} (hn : 0 < n) :
    Real.sqrt (2 * (n : ℝ)) ≤ 4 * (a n : ℝ) - n := by
  obtain ⟨d, xs, hd, hx, hn', hv, hs⟩ := attained hn
  obtain ⟨hp, hb⟩ := aggregate hd xs hx
  rw [hn'] at hp
  rw [hn', hv] at hb
  have hc : (xs.length : ℤ) + 2 * d + 3 ≤ 8 * (a n : ℤ) - 2 * n := by
    have h1 : 1 ≤ (xs.map score).sum := hs
    nlinarith
  have h : (xs.length : ℝ) + 2 * d + 3 ≤ 8 * (a n : ℝ) - 2 * n := by
    exact_mod_cast hc
  have h' : (n : ℝ) ≤ xs.length * ((d : ℝ) + 1) := by exact_mod_cast hp
  apply Real.sqrt_le_iff.mpr
  have h0 : (0 : ℝ) ≤ xs.length + 2 * ((d : ℝ) + 1) := by positivity
  exact ⟨by linarith, by
    nlinarith [sq_nonneg ((xs.length : ℝ) - 2 * (d + 1 : ℝ)),
      pow_le_pow_left₀ h0 (show (xs.length : ℝ) + 2 * (d + 1 : ℝ) ≤
        2 * (4 * (a n : ℝ) - n) by linarith) 2]⟩

/-- Win u districts of size 2v−1. Lose u−1 districts with zero votes,
reducing g of those from size 2v to size 2v−1. -/
theorem construction {n u v g : ℕ} (hv : 0 < v) (hg : g < u)
    (hn : 4 * u * v = n + u + 2 * v + g) : feasible n (u * v) := by
  let d := 2 * v - 1
  let b := u - 1 - g
  have hd : d + 1 = 2 * v := by
    unfold d
    omega
  have hb : b + 1 + g = u := by
    unfold b
    omega
  have hd' : 1 ≤ d := by omega
  let won : District := ⟨d, v⟩
  let small : District := ⟨d, 0⟩
  let large : District := ⟨d + 1, 0⟩
  refine ⟨d, List.replicate u won ++ List.replicate g small ++ List.replicate b large,
    hd', ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
      simp [admissible, won, small, large]
    omega
  · simp only [List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, smul_eq_mul, won, small, large]
    nlinarith [congrArg (fun x => (u + g) * x) hd, congrArg (fun x => x * (d + 1)) hb]
  · simp [List.sum_replicate, won, small, large]
  · have hw : score won = 1 := by simp [score, won, show d < 2 * v by omega]
    have hs : score small = -1 := by simp [score, small, show 0 < d by omega]
    have hl : score large = -1 := by simp [score, large]
    simp only [List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, hw, hs, hl, nsmul_eq_mul]
    omega

/-- The unrounded discriminant for a fixed sum u+2v. -/
private def disc (n z : ℕ) : ℕ :=
  (z + 3) * (z + 3) - (2 * (z + 3) + 2 * n)

private theorem disc_bounds {n z : ℕ}
    (lo : z * z ≤ 2 * n) (hi : 2 * n < (z + 1) * (z + 1)) :
    disc n z + (2 * (z + 3) + 2 * n) = (z + 3) * (z + 3) ∧
    2 * z ≤ disc n z ∧ disc n z ≤ 4 * z + 3 := by
  have h : 2 * (z + 3) + 2 * n ≤ (z + 3) * (z + 3) := by nlinarith
  have eq : disc n z + (2 * (z + 3) + 2 * n) = (z + 3) * (z + 3) :=
    Nat.sub_add_cancel h
  exact ⟨eq, by nlinarith, by nlinarith⟩

/-- Round the smaller linear factor up so the difference t = u−2v
lies in the correct residue class modulo four, just below the square root. -/
private theorem rounded {n z : ℕ} (hz : 512 ≤ z)
    (lo : z * z ≤ 2 * n) (hi : 2 * n < (z + 1) * (z + 1)) :
    4 * a n ≤ n + z + 11 + 4 * (disc n z).sqrt := by
  obtain ⟨heq, hlow, hhigh⟩ := disc_bounds lo hi
  let r := (disc n z).sqrt
  have hr : r * r ≤ disc n z := Nat.sqrt_le _
  have hr' : disc n z < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have hrlo : 4 ≤ r := by
    by_contra! h
    have h' := Nat.mul_self_le_mul_self (show r + 1 ≤ 4 by omega)
    omega
  have hrhi : 8 * r + 16 ≤ z := by
    have hin : (64 : ℤ) * r ≤ (r : ℤ) * r + 1024 := by
      nlinarith only [sq_nonneg ((r : ℤ) - 32)]
    have hint : 64 * r ≤ r * r + 1024 := by exact_mod_cast hin
    omega
  let s := z + 3
  let v := (s + 3 - r) / 4
  let t := s - 4 * v
  let u := s - 2 * v
  have hv : 0 < v := by
    unfold v s
    omega
  have ht : t ≤ r ∧ r < t + 4 := by
    unfold t v s
    omega
  have hu : u + 2 * v = s := by
    unfold u v s
    omega
  have hu' : t + 2 * v = u := by
    unfold t u v s
    omega
  have htlo : t * t ≤ disc n z := (Nat.mul_self_le_mul_self ht.1).trans hr
  have hthi : disc n z < (t + 4) * (t + 4) :=
    hr'.trans_le (Nat.mul_self_le_mul_self ht.2)
  have capacity : 8 * (u * v) + t * t = (z + 3) * (z + 3) := by
    change 8 * (u * v) + t * t = s * s
    rw [← hu, ← hu']
    ring
  let g := 4 * u * v - (n + s)
  have room : n + s ≤ 4 * u * v := by
    unfold s
    linarith only [capacity, heq, htlo]
  have gap : g + (n + s) = 4 * u * v := Nat.sub_add_cancel room
  have small : g < 4 * t + 8 := by
    unfold s at gap
    linarith only [capacity, heq, gap, hthi]
  have hg : g < u := by
    unfold s at hu
    omega
  have hwin := construction (n := n) hv hg (by omega)
  have best : a n ≤ u * v := Nat.sInf_le (s := {v | feasible n v}) hwin
  change 4 * a n ≤ n + z + 11 + 4 * r
  unfold s at gap
  linarith only [best, gap, small, ht.1]

/-- A uniform upper estimate, including the loss caused by integer rounding. -/
theorem upper {n : ℕ} (hn : 131072 ≤ n) :
    4 * (a n : ℝ) - n ≤ Real.sqrt 2 * Real.sqrt n + 11 + 16 * Real.sqrt (Real.sqrt n) := by
  let z := (2 * n).sqrt
  let r := (disc n z).sqrt
  have lo : z * z ≤ 2 * n := Nat.sqrt_le _
  have hi : 2 * n < (z + 1) * (z + 1) := Nat.lt_succ_sqrt _
  have hz : 512 ≤ z := by
    by_contra! h
    have h' := Nat.mul_self_le_mul_self (show z + 1 ≤ 512 by omega)
    omega
  have h1 : 4 * (a n : ℝ) ≤ n + (z : ℝ) + 11 + 4 * r := by
    exact_mod_cast rounded hz lo hi
  have h2 : (z : ℝ) ≤ Real.sqrt 2 * Real.sqrt n := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast lo
  have h3 : (r : ℝ) * r ≤ 4 * z + 3 := by
    exact_mod_cast (Nat.sqrt_le (disc n z)).trans (disc_bounds lo hi).2.2
  have hn' : (1 : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    simpa using (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have h4 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have h5 : (r : ℝ) ≤ 4 * Real.sqrt (Real.sqrt n) := by
    have hs := Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))
    have h6 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (n : ℝ))
    nlinarith [Real.sqrt_nonneg (Real.sqrt n)]
  linarith

/-- The exact limit proposed numerically in A380377. -/
theorem limit :
    Tendsto (fun n : ℕ => ((a n : ℝ) - n / 4) / Real.sqrt n)
      atTop (𝓝 (Real.sqrt 2 / 4)) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h
  have hi : Tendsto (fun n : ℕ => Real.sqrt 2 / 4 +
      (11 / 4) / Real.sqrt n + 4 / Real.sqrt (Real.sqrt n)) atTop (𝓝 (Real.sqrt 2 / 4)) := by
    simpa using ((tendsto_const_nhds (x := Real.sqrt 2 / 4)).add
      (h.const_div_atTop (11 / 4))).add (h'.const_div_atTop 4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : 0 < Real.sqrt (n : ℝ) := by positivity
    have hl := lower hn
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hl
    exact (le_div_iff₀ pos).mpr (by linarith)
  · filter_upwards [eventually_ge_atTop 131072] with n hn
    have hn' : 0 < n := by omega
    have pos : 0 < Real.sqrt (n : ℝ) := by positivity
    have pos' : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := by positivity
    apply (div_le_iff₀ pos).mpr
    have cancel : 4 / Real.sqrt (Real.sqrt n) * Real.sqrt n =
        4 * Real.sqrt (Real.sqrt n) := by
      rw [div_mul_eq_mul_div, div_eq_iff pos'.ne']
      nlinarith [Real.sq_sqrt pos.le]
    rw [add_mul, add_mul, cancel, div_mul_cancel₀ _ pos.ne']
    linarith [upper hn]

end BalancedVote
