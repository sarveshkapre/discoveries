module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The last even-district optimum in balanced elections

[OEIS A380383](https://oeis.org/A380383) asks whether 342 is the final such
electorate. We prove an even-district lower bound, verify the endpoint,
then construct cheaper elections above it. The election definitions and
the rounding construction are reused from the A380377 proof in PR #165.
-/

namespace LastEven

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
      List.sum_replicate, nsmul_eq_mul, won, small, large]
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

/-- The exact OEIS membership predicate, permitting tied districts. -/
def evenOptimum (n : ℕ) : Prop :=
  ∃ (d : ℕ) (xs : List District), 1 ≤ d ∧ (∀ x ∈ xs, admissible d x) ∧
    (xs.map District.size).sum = n ∧ (xs.map District.votes).sum = a n ∧
    0 < (xs.map score).sum ∧ Even xs.length

private def nonloss (x : District) : ℤ := if 2 * x.votes < x.size then 0 else 1

/-- With smaller size 2v−1, a nonloss costs at least v votes.
Winning in a large district costs one extra. -/
private theorem odd_local {d : ℕ} {v : ℤ} (hd : (d : ℤ) = 2 * v - 1)
    {x : District} (hx : admissible d x) :
    v * nonloss x ≤ (x.votes : ℤ) ∧
    x.size + score x + 1 ≤ 2 * v + x.votes - (v - 1) * nonloss x := by
  unfold admissible at hx
  unfold nonloss score
  split_ifs <;> simp <;> omega

/-- With smaller size 2v−2, ties can save one vote, wins cannot. -/
private theorem even_local {d : ℕ} {v : ℤ} (hd : (d : ℤ) = 2 * v - 2)
    {x : District} (hx : admissible d x) :
    (x.size : ℤ) ≤ 2 * v - 1 ∧
    (v - 2) * nonloss x + 1 + score x ≤ (x.votes : ℤ) := by
  unfold admissible at hx
  unfold nonloss score
  split_ifs <;> simp <;> omega

private theorem nonloss_bound (xs : List District) :
    (xs.map score).sum + xs.length ≤ 2 * (xs.map nonloss).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    unfold score nonloss at *
    split_ifs <;> omega

private theorem odd_sum {d : ℕ} {v : ℤ} (hd : (d : ℤ) = 2 * v - 1)
    {xs : List District} (hx : ∀ x ∈ xs, admissible d x) :
    v * (xs.map nonloss).sum ≤ ((xs.map District.votes).sum : ℤ) ∧
    ((xs.map District.size).sum : ℤ) + (xs.map score).sum + xs.length ≤
      2 * v * xs.length + (xs.map District.votes).sum - (v - 1) * (xs.map nonloss).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    obtain ⟨ha, hb⟩ := ih hx.2
    obtain ⟨hc, hd'⟩ := odd_local hd hx.1
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

private theorem even_sum {d : ℕ} {v : ℤ} (hd : (d : ℤ) = 2 * v - 2)
    {xs : List District} (hx : ∀ x ∈ xs, admissible d x) :
    ((xs.map District.size).sum : ℤ) ≤ (2 * v - 1) * xs.length ∧
    (v - 2) * (xs.map nonloss).sum + xs.length + (xs.map score).sum ≤
      ((xs.map District.votes).sum : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    obtain ⟨ha, hb⟩ := ih hx.2
    obtain ⟨hc, hd'⟩ := even_local hd hx.1
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

/-- Every positive margin needs at least floor(k/2)+1 nonlosses.
The two alternatives correspond to the parity of the smaller district size. -/
private theorem estimates {d n V : ℕ} {xs : List District} (hd : 1 ≤ d)
    (hx : ∀ x ∈ xs, admissible d x)
    (hn : (xs.map District.size).sum = n) (hv : (xs.map District.votes).sum = V)
    (hs : 0 < (xs.map score).sum) (k b : ℤ)
    (hk : (xs.length : ℤ) = k) (hb : 2 * b ≤ k + 2) :
    ∃ v : ℤ, 1 ≤ v ∧
      ((v * b ≤ (V : ℤ) ∧ (n : ℤ) + 1 + k ≤ 2 * v * k + V - (v - 1) * b) ∨
       (2 ≤ v ∧ (n : ℤ) ≤ (2 * v - 1) * k ∧ (v - 2) * b + k + 1 ≤ (V : ℤ))) := by
  have h := nonloss_bound xs
  have hmin : b ≤ (xs.map nonloss).sum := by omega
  let v : ℤ := d / 2 + 1
  have hv' : 1 ≤ v := by unfold v; omega
  refine ⟨v, hv', ?_⟩
  by_cases hodd : (d : ℤ) = 2 * v - 1
  · left
    obtain ⟨h1, h2⟩ := odd_sum hodd hx
    rw [hn, hv, hk] at h2
    rw [hv] at h1
    exact ⟨(mul_le_mul_of_nonneg_left hmin (by omega : 0 ≤ v)).trans h1,
      by linarith [mul_le_mul_of_nonneg_left hmin (by omega : 0 ≤ v - 1)]⟩
  · right
    have heven : (d : ℤ) = 2 * v - 2 := by unfold v at *; omega
    obtain ⟨h1, h2⟩ := even_sum heven hx
    rw [hn, hk] at h1
    rw [hv, hk] at h2
    refine ⟨by omega, h1, ?_⟩
    have h3 := mul_le_mul_of_nonneg_left hmin (by omega : 0 ≤ v - 2)
    omega

private theorem even_algebra {n V m v : ℤ} (hm : 0 ≤ m) (hv : 1 ≤ v)
    (h : (v * (m + 1) ≤ V ∧ n + 1 + 2 * m ≤ 2 * v * (2 * m) + V - (v - 1) * (m + 1)) ∨
      (2 ≤ v ∧ n ≤ (2 * v - 1) * (2 * m) ∧ (v - 2) * (m + 1) + 2 * m + 1 ≤ V)) :
    0 ≤ 4 * V - n - 1 ∧ 4 * n ≤ (4 * V - n - 1) ^ 2 := by
  rcases h with ⟨ha, hb⟩ | ⟨_, ha, hb⟩
  · let e := V - v * (m + 1)
    have he : 0 ≤ e := sub_nonneg.mpr ha
    have h1 : n ≤ m * (4 * v - 1) + e := by unfold e; linarith
    have h2 : m + 4 * v - 1 + 3 * e ≤ 4 * V - n - 1 := by unfold e; linarith
    have h3 : 0 ≤ m + 4 * v - 1 + 3 * e := by omega
    refine ⟨h3.trans h2, le_trans ?_ (pow_le_pow_left₀ h3 h2 2)⟩
    nlinarith [sq_nonneg (m - (4 * v - 1)), mul_nonneg he (show 0 ≤ m + 4 * v - 2 by omega)]
  · have h2 : 2 * m + 4 * v - 5 ≤ 4 * V - n - 1 := by linarith
    have h3 : 0 ≤ 2 * m + 4 * v - 5 := by omega
    refine ⟨h3.trans h2, le_trans ?_ (pow_le_pow_left₀ h3 h2 2)⟩
    nlinarith [sq_nonneg (2 * m - 3),
      mul_nonneg (show 0 ≤ 2 * v - 1 by omega) (show 0 ≤ v - 2 by omega)]

/-- In integral form, the premium for an even district count is at least 1+2√n. -/
theorem even_lower {n V d : ℕ} {xs : List District} (hd : 1 ≤ d)
    (hx : ∀ x ∈ xs, admissible d x)
    (hn : (xs.map District.size).sum = n) (hv : (xs.map District.votes).sum = V)
    (hs : 0 < (xs.map score).sum) (he : Even xs.length) :
    4 * n ≤ (4 * V - (n + 1)) ^ 2 := by
  obtain ⟨m, hm⟩ := he
  obtain ⟨v, hv', h⟩ :=
    estimates hd hx hn hv hs (2 * m) (m + 1) (by omega) (by omega)
  obtain ⟨hl, hu⟩ := even_algebra (by omega) hv' h
  have hab : n + 1 ≤ 4 * V := by omega
  exact_mod_cast (show 4 * (n : ℤ) ≤ ((4 * V - (n + 1) : ℕ) : ℤ) ^ 2 by
    rw [Nat.cast_sub hab]
    push_cast
    rw [← sub_sub]
    exact hu)

private theorem endpoint_bound {V : ℕ} (h : feasible 342 V) : 95 ≤ V := by
  obtain ⟨d, xs, hd, hx, hp, hv, hs⟩ := h
  by_contra! hV
  by_cases he : Even xs.length
  · have hl := even_lower hd hx hp hv hs he
    have hb := Nat.pow_le_pow_left (show 4 * V - (342 + 1) ≤ 33 by omega) 2
    omega
  · let m : ℤ := xs.length / 2 + 1
    have hk : (xs.length : ℤ) = 2 * m - 1 := by
      rw [Nat.even_iff] at he
      unfold m
      omega
    have hm : 1 ≤ m := by omega
    obtain ⟨v, hv', ha⟩ := estimates hd hx hp hv hs _ m hk (by omega)
    norm_num at ha
    have hb : v * m ≤ V ∧ 342 ≤ 3 * v * m - m - 2 * v + (V : ℤ) := by
      rcases ha with ⟨ha, hb⟩ | ⟨_, ha, hb⟩ <;> constructor <;> linarith
    obtain ⟨h1, h2⟩ := hb
    have hvmax : v ≤ 16 := by linarith
    interval_cases v <;> omega

private def endpoint : List District :=
  List.replicate 18 (⟨9, 5⟩ : District) ++ [⟨10, 5⟩] ++ List.replicate 17 ⟨10, 0⟩

private theorem endpoint_admissible : ∀ x ∈ endpoint, admissible 9 x := by
  simp [endpoint, admissible]

private theorem endpoint_figures :
    (endpoint.map District.size).sum = 342 ∧ (endpoint.map District.votes).sum = 95 ∧
    0 < (endpoint.map score).sum ∧ Even endpoint.length := by
  rw [Nat.even_iff]
  decide

theorem value_342 : a 342 = 95 := by
  obtain ⟨hs, hv, hm, _⟩ := endpoint_figures
  have win : feasible 342 95 := ⟨9, endpoint, by decide, endpoint_admissible, hs, hv, hm⟩
  exact le_antisymm (Nat.sInf_le (s := {v | feasible 342 v}) win)
    (endpoint_bound (attained (by decide)))

theorem at_342 : evenOptimum 342 := by
  unfold evenOptimum
  rw [value_342]
  exact ⟨9, endpoint, by decide, endpoint_admissible, endpoint_figures⟩

/-- A strict gap from the even-district lower bound. -/
private def below (n : ℕ) : Prop := (4 * a n - (n + 1)) ^ 2 < 4 * n

private theorem tail {n : ℕ} (hn : 131072 ≤ n) : below n := by
  let z := (2 * n).sqrt
  let r := (disc n z).sqrt
  have lo : z * z ≤ 2 * n := Nat.sqrt_le _
  have hi : 2 * n < (z + 1) * (z + 1) := Nat.lt_succ_sqrt _
  have hz : 512 ≤ z := by
    by_contra! h
    have h' := Nat.mul_self_le_mul_self (show z + 1 ≤ 512 by omega)
    omega
  have hb : 4 * a n ≤ n + z + 11 + 4 * r := rounded hz lo hi
  have hr : r * r ≤ 4 * z + 3 :=
    (Nat.sqrt_le (disc n z)).trans (disc_bounds lo hi).2.2
  have h40 : 80 * r ≤ r * r + 1600 := by
    have h : (80 : ℤ) * r ≤ (r : ℤ) * r + 1600 := by
      nlinarith only [sq_nonneg ((r : ℤ) - 40)]
    exact_mod_cast h
  have h : 5 * (4 * a n - (n + 1)) ≤ 7 * z := by omega
  have hsq := Nat.pow_le_pow_left h 2
  unfold below
  linarith only [hsq, lo, hn]

/-- The near-boundary variant. Add q voters to distinct winning districts,
paying one extra vote in each. This fills small gaps between capacities. -/
private theorem enlarge {n u v q : ℕ} (hu : 0 < u) (hv : 0 < v) (hq : q ≤ u)
    (hn : 4 * u * v + q = n + u + 2 * v) : feasible n (u * v + q) := by
  let d := 2 * v - 1
  have hd : d + 1 = 2 * v := by unfold d; omega
  have hd' : 1 ≤ d := by omega
  let small : District := ⟨d, v⟩
  let large : District := ⟨d + 1, v + 1⟩
  let lost : District := ⟨d + 1, 0⟩
  refine ⟨d, List.replicate (u - q) small ++ List.replicate q large ++
    List.replicate (u - 1) lost, hd', ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
      simp [admissible, small, large, lost] <;> omega
  · simp only [List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, small, large, lost]
    have h1 : u - 1 + 1 = u := by omega
    have h2 : u - q + q = u := Nat.sub_add_cancel hq
    nlinarith [congrArg (fun x => (2 * u) * x) hd, congrArg (fun x => x * d) h2,
      congrArg (fun x => x * (d + 1)) h1]
  · simp only [List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, nsmul_eq_mul, small, large, lost]
    nlinarith [congrArg (fun x => x * v) (Nat.sub_add_cancel hq)]
  · have hw : score small = 1 := by simp [score, small, show d < 2 * v by omega]
    have hs : score large = 1 := by simp [score, large, show d + 1 < 2 * (v + 1) by omega]
    have hl : score lost = -1 := by simp [score, lost]
    simp only [List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, hw, hs, hl, nsmul_eq_mul]
    omega

private def capacity (u v : ℕ) : ℕ := 4 * u * v - (u + 2 * v)

/-- A certificate starts at s and ends at the larger of s and the capacity. -/
private def fits (s u v : ℕ) : Bool :=
  let c := capacity u v
  decide (0 < u ∧ 0 < v ∧ u + 2 * v ≤ 4 * u * v ∧
    c < s + u ∧ s ≤ c + u ∧ (4 * (u * v + (s - c)) - (s + 1)) ^ 2 < 4 * s)

private theorem interval {s u v n : ℕ} (h : fits s u v)
    (hl : s ≤ n) (hr : n ≤ max s (capacity u v)) : below n := by
  let c := capacity u v
  simp only [fits, decide_eq_true_eq] at h
  obtain ⟨hu, hv, hc, h1, h2, h3⟩ := h
  have hcap : c + (u + 2 * v) = 4 * u * v := Nat.sub_add_cancel hc
  have hn : feasible n (u * v + (s - c)) := by
    by_cases hsc : s ≤ c
    · rw [Nat.sub_eq_zero_of_le hsc, Nat.add_zero]
      have hn' : n ≤ c := by rw [max_eq_right hsc] at hr; exact hr
      exact construction (g := c - n) hv (by omega) (by omega)
    · have hn' : n = s := by rw [max_eq_left (le_of_not_ge hsc)] at hr; omega
      exact enlarge hu hv (by omega) (by omega)
  have hmin : a n ≤ u * v + (s - c) := Nat.sInf_le (s := {v | feasible n v}) hn
  unfold below
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (show 4 * a n - (n + 1) ≤
    4 * (u * v + (s - c)) - (s + 1) by omega) 2) (h3.trans_le (by omega))

private def check : ℕ → List (ℕ × ℕ) → Bool
  | s, [] => decide (131072 ≤ s)
  | s, (u, v) :: rest => fits s u v && check (max s (capacity u v) + 1) rest

private theorem check_sound {s n : ℕ} (pairs : List (ℕ × ℕ))
    (h : check s pairs) (hs : s ≤ n) : below n := by
  induction pairs generalizing s with
  | nil =>
    simp only [check, decide_eq_true_eq] at h
    exact tail (h.trans hs)
  | cons pair rest ih =>
    obtain ⟨u, v⟩ := pair
    rw [check, Bool.and_eq_true] at h
    by_cases h' : n ≤ max s (capacity u v)
    · exact interval h.1 hs h'
    · exact ih h.2 (by omega)

/-- Consecutive intervals start at 343, then one past the preceding right
endpoint. Each pair (u,v) is checked by 'fits'. Regenerate using check_cutoff.py. -/
private def witnesses : List (ℕ × ℕ) := [
    (19, 5), (16, 6), (14, 7), (20, 5), (17, 6), (13, 8), (15, 7),
    (18, 6), (11, 10), (16, 7), (23, 5), (13, 9), (15, 8), (11, 11),
    (11, 11), (31, 4), (25, 5), (18, 7), (16, 8), (13, 10), (19, 7),
    (17, 8), (23, 6), (20, 7), (13, 11), (18, 8), (21, 7), (15, 10),
    (17, 9), (13, 12), (13, 12), (13, 12), (13, 12), (20, 8), (18, 9),
    (15, 11), (21, 8), (19, 9), (29, 6), (22, 8), (22, 8), (20, 9),
    (23, 8), (17, 11), (19, 10), (24, 8), (15, 13), (22, 9), (20, 10),
    (17, 12), (26, 8), (21, 10), (21, 10), (21, 10), (21, 10), (43, 5),
    (24, 9), (22, 10), (28, 8), (19, 12), (29, 8), (26, 9), (17, 14),
    (22, 11), (41, 6), (31, 8), (21, 12), (32, 8), (26, 10), (24, 11),
    (19, 14), (27, 10), (21, 13), (23, 12), (28, 10), (28, 10), (19, 15),
    (17, 17), (29, 10), (21, 14), (23, 13), (19, 16), (28, 11), (26, 12),
    (21, 15), (32, 10), (25, 13), (30, 11), (37, 9), (28, 12), (31, 11),
    (23, 15), (25, 14), (32, 11), (21, 17), (19, 19), (28, 13), (41, 9),
    (31, 12), (29, 13), (38, 10), (35, 11), (30, 13), (28, 14), (33, 12),
    (25, 16), (27, 15), (41, 10), (23, 18), (38, 11), (47, 9), (25, 17),
    (43, 10), (29, 15), (21, 21), (37, 12), (32, 14), (41, 11), (38, 12),
    (23, 20), (31, 15), (47, 10), (25, 19), (37, 13), (27, 18), (41, 12),
    (31, 16), (25, 20), (23, 22), (34, 15), (43, 12), (29, 18), (33, 16),
    (41, 13), (49, 11), (34, 16), (25, 22), (37, 15), (33, 17), (27, 21),
    (44, 13), (34, 17), (39, 15), (37, 16), (46, 13), (43, 14), (38, 16),
    (41, 15), (27, 23), (33, 19), (35, 18), (49, 13), (40, 16), (38, 17),
    (31, 21), (47, 14), (35, 19), (42, 16), (52, 13), (31, 22), (53, 13),
    (33, 21), (35, 20), (47, 15), (71, 10), (31, 23), (40, 18), (33, 22),
    (43, 17), (41, 18), (31, 24), (50, 15), (42, 18), (40, 19), (48, 16),
    (31, 25), (46, 17), (79, 10), (44, 18), (40, 20), (31, 26), (29, 28),
    (39, 21), (59, 14), (49, 17), (42, 20), (53, 16), (45, 19), (41, 21),
    (31, 28), (35, 25), (42, 21), (37, 24), (56, 16), (43, 21), (35, 26),
    (51, 18), (37, 25), (49, 19), (67, 14), (59, 16), (56, 17), (48, 20),
    (51, 19), (61, 16), (41, 24), (62, 16), (50, 20), (48, 21), (35, 29),
    (33, 31), (49, 21), (61, 17), (55, 19), (62, 17), (59, 18), (41, 26),
    (43, 25), (57, 19), (52, 21), (50, 22), (41, 27), (62, 18), (45, 25),
    (54, 21), (57, 20), (41, 28), (55, 21), (43, 27), (45, 26), (59, 20),
    (41, 29), (57, 21), (67, 18), (45, 27), (49, 25), (65, 19), (54, 23),
    (50, 25), (45, 28), (47, 27), (71, 18), (39, 33), (54, 24), (45, 29),
    (73, 18), (49, 27), (43, 31), (61, 22), (52, 26), (68, 20), (57, 24),
    (53, 26), (73, 19), (45, 31), (54, 26), (47, 30), (71, 20), (55, 26),
    (60, 24), (58, 25), (73, 20), (49, 30), (51, 29), (62, 24), (68, 22),
    (43, 35), (56, 27), (39, 39), (51, 30), (67, 23), (47, 33), (71, 22),
    (56, 28), (83, 19), (61, 26), (57, 28), (73, 22), (85, 19), (58, 28),
    (43, 38), (53, 31), (57, 29), (45, 37), (67, 25), (51, 33), (77, 22),
    (55, 31), (66, 26), (64, 27), (60, 29), (73, 24), (43, 41), (77, 23),
    (66, 27), (69, 26), (43, 42), (55, 33), (63, 29), (68, 27), (66, 28),
    (62, 30), (72, 26), (57, 33), (61, 31), (76, 25), (49, 39), (62, 31),
    (69, 28), (72, 27), (85, 23), (53, 37), (68, 29), (64, 31), (57, 35),
    (59, 34), (63, 32), (78, 26), (68, 30), (57, 36), (59, 35), (67, 31),
    (55, 38), (70, 30), (66, 32), (85, 25), (61, 35), (74, 29), (83, 26),
    (70, 31), (59, 37), (61, 36), (69, 32), (74, 30), (77, 29), (68, 33),
    (61, 37), (63, 36), (76, 30), (79, 29), (72, 32), (61, 38), (63, 37),
    (67, 35), (76, 31), (79, 30), (70, 34), (63, 38), (86, 28), (55, 44),
    (76, 32), (94, 26), (63, 39), (65, 38), (69, 36), (78, 32), (76, 33),
    (97, 26), (65, 39), (91, 28), (80, 32), (78, 33), (76, 34), (59, 44),
    (87, 30), (82, 32), (85, 31), (63, 42), (76, 35), (81, 33), (84, 32),
    (73, 37), (97, 28), (88, 31), (83, 33), (81, 34), (71, 39), (87, 32),
    (65, 43), (78, 36), (83, 34), (81, 35), (75, 38), (106, 27), (115, 25),
    (78, 37), (100, 29), (94, 31), (101, 29), (109, 27), (82, 36), (69, 43),
    (71, 42), (81, 37), (86, 35), (89, 34), (80, 38), (65, 47), (93, 33),
    (67, 46), (86, 36), (61, 51), (71, 44), (73, 43), (83, 38), (88, 36),
    (86, 37), (82, 39), (73, 44), (75, 43), (81, 40), (88, 37), (109, 30),
    (73, 45), (75, 44), (85, 39), (90, 37), (88, 38), (84, 40), (75, 45),
    (113, 30), (92, 37), (90, 38), (101, 34), (75, 46), (77, 45), (87, 40),
    (92, 38), (90, 39), (86, 41), (77, 46), (79, 45), (94, 38), (97, 37),
    (103, 35), (71, 51), (107, 34), (87, 42), (94, 39), (92, 40), (88, 42),
    (79, 47), (113, 33), (107, 35), (99, 38), (118, 32), (79, 48), (81, 47),
    (85, 45), (113, 34), (94, 41), (88, 44), (81, 48), (93, 42), (109, 36),
    (101, 39), (92, 43), (137, 29), (83, 48), (87, 46), (67, 60), (109, 37),
    (90, 45), (113, 36), (95, 43), (100, 41), (71, 58), (106, 39), (83, 50),
    (85, 49), (89, 47), (100, 42), (111, 38), (77, 55), (109, 39), (97, 44),
    (102, 42), (100, 43), (127, 34), (85, 51), (87, 50), (91, 48), (107, 41),
    (119, 37), (85, 52), (87, 51), (99, 45), (104, 43), (102, 44), (85, 53),
    (87, 52), (77, 59), (95, 48), (109, 42), (112, 41), (87, 53), (89, 52),
    (101, 46), (106, 44), (104, 45), (100, 47), (118, 40), (103, 46), (122, 39),
    (111, 43), (114, 42), (89, 54), (127, 38), (103, 47), (108, 45), (122, 40),
    (79, 62), (91, 54), (137, 36), (99, 50), (108, 46), (116, 43), (91, 55),
    (75, 67), (123, 41), (110, 46), (127, 40), (104, 49), (119, 43), (107, 48),
    (112, 46), (110, 47), (91, 57), (127, 41), (95, 55), (122, 43), (117, 45),
    (151, 35), (93, 57), (95, 56), (109, 49), (134, 40), (112, 48), (93, 58),
    (95, 57), (151, 36), (101, 54), (119, 46), (134, 41), (106, 52), (97, 57),
    (111, 50), (116, 48), (127, 44), (79, 71), (134, 42), (99, 57), (103, 55),
    (121, 47), (124, 46), (108, 53), (99, 58), (131, 44), (89, 65), (129, 45),
    (112, 52), (79, 74), (115, 51), (109, 54), (123, 48), (79, 75), (110, 54),
    (101, 59), (115, 52), (120, 50), (140, 43), (99, 61), (101, 60), (95, 64),
    (113, 54), (125, 49), (128, 48), (137, 45), (103, 60), (117, 53), (127, 49),
    (120, 52), (101, 62), (103, 61), (97, 65), (111, 57), (127, 50), (118, 54),
    (139, 46), (121, 53), (117, 55), (129, 50), (132, 49), (118, 55), (148, 44),
    (139, 47), (115, 57), (143, 46), (120, 55), (154, 43), (123, 54), (119, 56),
    (152, 44), (129, 52), (127, 53), (125, 54), (111, 61), (151, 45), (142, 48),
    (129, 53), (140, 49), (111, 62), (117, 59), (161, 43), (124, 56), (134, 52),
    (152, 46), (123, 57), (105, 67), (126, 56), (120, 59), (111, 64), (132, 54),
    (149, 48), (175, 41), (109, 66), (111, 65), (127, 57), (137, 53), (155, 47),
    (126, 58), (141, 52), (129, 57), (119, 62), (148, 50), (128, 58), (133, 56),
    (141, 53), (119, 63), (109, 69), (154, 49), (87, 87), (115, 66), (141, 54),
    (134, 57), (97, 79), (126, 61), (164, 47), (131, 59), (136, 57), (101, 77),
    (130, 60), (163, 48), (133, 59), (123, 64), (149, 53), (132, 60), (137, 58),
    (166, 48), (131, 61), (167, 48), (141, 57), (139, 58), (147, 55), (153, 53),
    (166, 49), (151, 54), (141, 58), (139, 59), (175, 47), (133, 62), (176, 47),
    (143, 58), (130, 64), (107, 78), (135, 62), (115, 73), (138, 61), (134, 63),
    (146, 58), (137, 62), (142, 60), (178, 48), (136, 63), (121, 71), (139, 62),
    (133, 65), (170, 51), (138, 63), (153, 57), (159, 55), (179, 49), (157, 56),
    (152, 58), (136, 65), (143, 62), (117, 76), (182, 49), (149, 60), (147, 61),
    (145, 62), (127, 71), (133, 68), (193, 47), (149, 61), (172, 53), (145, 63),
    (129, 71), (167, 55), (151, 61), (149, 62), (113, 82), (163, 57), (121, 77),
    (146, 64), (142, 66), (127, 74), (145, 65), (137, 69), (158, 60), (144, 66),
    (127, 75), (154, 62), (133, 72), (196, 49), (166, 58), (127, 76), (121, 80),
    (147, 66), (139, 70), (119, 82), (146, 67), (109, 90), (149, 66), (145, 68),
    (103, 96), (168, 59), (142, 70), (178, 56), (135, 74), (159, 63), (162, 62),
    (190, 53), (174, 58), (115, 88), (139, 73), (159, 64), (157, 65), (119, 86),
    (135, 76), (127, 81), (191, 54), (188, 55), (146, 71), (135, 77), (193, 54),
    (177, 59), (161, 65), (159, 66), (167, 63), (137, 77), (149, 71), (156, 68),
    (197, 54), (135, 79), (155, 69), (143, 75), (168, 64), (154, 70), (115, 94),
    (129, 84), (153, 71), (165, 66), (156, 70), (150, 73), (180, 61), (172, 64),
    (178, 62), (158, 70), (154, 72), (171, 65), (199, 56), (153, 73), (160, 70),
    (197, 57), (168, 67), (171, 66), (164, 69), (183, 62), (175, 65), (181, 63),
    (161, 71), (157, 73), (169, 68), (167, 69), (152, 76), (143, 81), (147, 79),
    (164, 71), (162, 72), (158, 74), (186, 63), (178, 66), (151, 78), (164, 72),
    (133, 89), (172, 69), (163, 73), (151, 79), (184, 65), (162, 74), (119, 101),
    (165, 73), (161, 75), (178, 68), (181, 67), (143, 85), (131, 93), (177, 69),
    (159, 77), (208, 59), (164, 75), (137, 90), (167, 74), (177, 70), (180, 69),
    (166, 75), (158, 79), (129, 97), (196, 64), (127, 99), (137, 92), (162, 78),
    (123, 103), (153, 83), (190, 67), (145, 88), (164, 78), (171, 75), (153, 84),
    (161, 80), (145, 89), (168, 77), (131, 99), (200, 65), (157, 83), (184, 71),
    (135, 97), (175, 75), (153, 86), (157, 84), (117, 113), (184, 72), (166, 80),
    (153, 87), (139, 96), (176, 76), (123, 109), (184, 73), (153, 88), (173, 78),
    (178, 76), (191, 71), (197, 69), (131, 104), (187, 73), (171, 80), (149, 92),
    (151, 91), (145, 95), (177, 78), (173, 80), (204, 68), (176, 79), (181, 77),
    (194, 72), (175, 80), (167, 84), (178, 79), (174, 81), (214, 66), (149, 95),
    (173, 82), (180, 79), (190, 75), (207, 69), (159, 90), (151, 95), (182, 79),
    (203, 71), (157, 92), (188, 77), (186, 78), (131, 111), (155, 94), (149, 98),
    (190, 77), (188, 78), (167, 88), (143, 103), (133, 111), (172, 86), (183, 81),
    (179, 83), (204, 73), (199, 75), (176, 85), (153, 98), (133, 113), (251, 60),
    (191, 79), (199, 76), (163, 93), (214, 71), (188, 81), (159, 96), (161, 95),
    (210, 73), (167, 92), (175, 88), (147, 105), (182, 85), (204, 76), (239, 65),
    (181, 86), (195, 80), (193, 81), (178, 88), (157, 100), (171, 92), (216, 73),
    (200, 79), (214, 74), (230, 69), (171, 93), (161, 99), (213, 75), (184, 87),
    (191, 84), (201, 80), (204, 79), (190, 85), (195, 83), (159, 102), (189, 86),
    (181, 90), (212, 77), (188, 87), (169, 97), (155, 106), (185, 89), (223, 74),
    (159, 104), (227, 73), (205, 81), (157, 106), (153, 109), (217, 77), (197, 85),
    (173, 97), (177, 95), (203, 83), (201, 84), (188, 90), (157, 108), (177, 96),
    (198, 86), (161, 106), (190, 90), (209, 82), (229, 75), (239, 72), (233, 74),
    (163, 106), (199, 87), (209, 83), (183, 95), (133, 131), (239, 73), (190, 92),
    (151, 116), (195, 90), (157, 112), (263, 67), (194, 91), (201, 88), (211, 84),
    (214, 83), (200, 89), (196, 91), (143, 125), (199, 90), (193, 93), (165, 109),
    (212, 85), (177, 102), (163, 111), (185, 98), (173, 105), (222, 82), (192, 95),
    (247, 74), (218, 84), (139, 132), (202, 91), (169, 109), (260, 71), (201, 92),
    (213, 87), (211, 88), (159, 117), (233, 80), (203, 92), (197, 95), (155, 121),
    (216, 87), (269, 70), (245, 77), (189, 100), (177, 107), (179, 106), (196, 97),
    (254, 75), (203, 94), (239, 80), (206, 93), (237, 81), (163, 118), (219, 88),
    (157, 123), (208, 93), (213, 91), (234, 83), (207, 94), (201, 97), (222, 88),
    (225, 87), (185, 106), (177, 111), (193, 102), (263, 75), (241, 82), (200, 99),
    (248, 80), (159, 125), (181, 110), (210, 95), (263, 76), (225, 89), (209, 96),
    (201, 100), (212, 95), (217, 93), (277, 73), (211, 96), (205, 99), (248, 82),
    (163, 125), (173, 118), (181, 113), (207, 99), (185, 111), (254, 81), (229, 90),
    (193, 107), (209, 99), (284, 73), (236, 88), (204, 102), (278, 75), (177, 118),
    (225, 93), (241, 87), (208, 101), (217, 97), (222, 95), (187, 113), (268, 79),
    (210, 101), (231, 92), (234, 91), (254, 84), (225, 95), (177, 121), (173, 124),
    (199, 108), (222, 97), (232, 93), (193, 112), (221, 98), (217, 100), (209, 104),
    (183, 119), (216, 101), (235, 93), (238, 92), (205, 107), (222, 99), (227, 97),
    (171, 129), (221, 100), (183, 121), (236, 94), (239, 93), (242, 92), (189, 118),
    (205, 109), (193, 116), (252, 89), (214, 105), (201, 112), (179, 126), (269, 84),
    (246, 92), (218, 104), (201, 113), (205, 111), (235, 97), (233, 98), (246, 93),
    (191, 120), (258, 89), (213, 108), (268, 86), (222, 104), (229, 101), (181, 128),
    (211, 110), (250, 93), (274, 85), (231, 101), (187, 125), (223, 105), (317, 74),
    (185, 127), (233, 101), (205, 115), (241, 98), (239, 99), (237, 100), (224, 106),
    (313, 76), (209, 114), (219, 109), (244, 98), (226, 106), (240, 100), (229, 105),
    (219, 110), (254, 95), (237, 102), (207, 117), (191, 127), (225, 108), (179, 136),
    (274, 89), (197, 124), (266, 92), (227, 108), (307, 80), (205, 120), (244, 101),
    (211, 117), (229, 108), (163, 152), (264, 94), (226, 110), (293, 85), (247, 101),
    (238, 105), (243, 103), (199, 126), (273, 92), (185, 136), (271, 93), (255, 99),
    (209, 121), (239, 106), (235, 108), (225, 113), (283, 90), (263, 97), (269, 95),
    (256, 100), (223, 115), (247, 104), (201, 128), (263, 98), (239, 108), (221, 117),
    (259, 100), (276, 94), (213, 122), (274, 95), (175, 149), (287, 91), (240, 109),
    (197, 133), (243, 108), (239, 110), (229, 115), (242, 109), (175, 151), (199, 133),
    (241, 110), (235, 113), (283, 94), (249, 107), (278, 96), (201, 133), (225, 119),
    (253, 106), (199, 135), (234, 115), (293, 92), (225, 120), (276, 98), (215, 126),
    (256, 106), (221, 123), (313, 87), (270, 101), (191, 143), (251, 109), (261, 105),
    (225, 122), (235, 117), (255, 108), (242, 114), (282, 98), (225, 123), (231, 120),
    (267, 104), (244, 114), (258, 108), (247, 113), (241, 116), (250, 112), (246, 114),
    (265, 106), (249, 113), (271, 104), (259, 109), (211, 134), (238, 119), (193, 147),
    (256, 111), (266, 107), (221, 129), (262, 109), (227, 126), (191, 150), (211, 136),
    (201, 143), (257, 112), (272, 106), (304, 95), (241, 120), (213, 136), (248, 117),
    (173, 168), (231, 126), (245, 119), (295, 99), (284, 103), (293, 100), (253, 116),
    (239, 123), (195, 151), (292, 101), (211, 140), (305, 97), (249, 119), (265, 112),
    (217, 137), (229, 130), (213, 140), (251, 119), (277, 108), (227, 132), (246, 122),
    (266, 113), (253, 119), (185, 163), (302, 100), (199, 152), (297, 102), (205, 148),
    (284, 107), (317, 96), (311, 98), (275, 111), (237, 129), (264, 116), (284, 108),
    (256, 120), (263, 117), (259, 119), (227, 136), (289, 107), (267, 116), (235, 132),
    (239, 130), (253, 123), (271, 115), (289, 108), (203, 154), (213, 147), (245, 128),
    (311, 101), (260, 121), (303, 104), (263, 120), (257, 123), (266, 119), (262, 121),
    (281, 113), (265, 120), (245, 130), (275, 116), (225, 142), (256, 125), (294, 109),
    (272, 118), (282, 114), (235, 137), (260, 124), (276, 117), (311, 104), (205, 158),
    (306, 106), (298, 109), (304, 107), (267, 122), (261, 125), (270, 121), (266, 123),
    (290, 113), (269, 122), (249, 132), (302, 109)]

private theorem covered : check 343 witnesses = true := by decide +kernel

/-- No larger electorate has an optimal election with an even number of districts. -/
theorem last (n : ℕ) (h : evenOptimum n) : n ≤ 342 := by
  by_contra! hn
  obtain ⟨d, xs, hd, hx, hp, hv, hs, he⟩ := h
  have hlt := check_sound witnesses covered (show 343 ≤ n by omega)
  exact (Nat.not_lt.mpr (even_lower hd hx hp hv hs he)) hlt

theorem maximum : evenOptimum 342 ∧ ∀ n, evenOptimum n → n ≤ 342 :=
  ⟨at_342, last⟩

end LastEven

/-! ## A sharp lower envelope and all its points of contact

For an odd number of districts, both parities of the smaller size lead to
the same product constraint. The slack in the cost and in the capacity is
kept separate. This allows us to recognize equality in the square bound.
-/

namespace LastEven

theorem odd_parameters {d n V : ℕ} {xs : List District}
    (hd : 1 ≤ d) (hx : ∀ x ∈ xs, admissible d x)
    (hp : (xs.map District.size).sum = n) (hv : (xs.map District.votes).sum = V)
    (hs : 0 < (xs.map score).sum) (he : ¬Even xs.length) :
    ∃ u v e g : ℤ, 1 ≤ u ∧ 1 ≤ v ∧ 0 ≤ e ∧ 0 ≤ g ∧ (xs.length : ℤ) = 2*u - 1 ∧
      (V : ℤ) = u*v + e ∧ (n : ℤ) = 4*u*v - u - 2*v + e - g := by
  let u : ℤ := xs.length / 2 + 1
  have hk : (xs.length : ℤ) = 2 * u - 1 := by
    rw [Nat.even_iff] at he
    unfold u
    omega
  obtain ⟨v, hv', ha⟩ := estimates hd hx hp hv hs _ u hk (by omega)
  refine ⟨u, v, V - u*v, 3*u*v - u - 2*v + V - n, by omega, hv', ?_, ?_, hk,
    by ring, by ring⟩ <;> rcases ha with ⟨ha, hb⟩ | ⟨_, ha, hb⟩ <;> linarith

theorem odd_square {u v e g n V : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (he : 0 ≤ e)
    (hg : 0 ≤ g) (hc : V = u*v + e) (hn : n = 4*u*v - u - 2*v + e - g) :
    0 ≤ 4*V-n-1 ∧
    2*n + 1 + (u - 2*v)^2 + 10*e + 6*g ≤ (4*V-n-1)^2 := by
  rw [hc, hn]
  have hu' : 2 ≤ u + 2*v - 1 := by omega
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ 3*e+g by omega), sq_nonneg (3*e+g)]

/-- All elections, including ties and arbitrary district counts. -/
theorem floor_and_rigidity {n V : ℕ} (hn : 0 < n) (hf : feasible n V) :
    2*n + 1 ≤ (4*V-(n+1))^2 ∧
    ((4*V-(n+1))^2 = 2*n + 1 →
      ∃ v : ℕ, 1 ≤ v ∧ n + 4*v = 8*v^2 ∧ V = 2*v^2) := by
  obtain ⟨d,xs,hd,hx,hp,hv,hs⟩ := hf
  by_cases he : Even xs.length
  · have hl := even_lower hd hx hp hv hs he
    omega
  obtain ⟨u,v,e,g,hu,hv,he,hg,_,hc,hN⟩ := odd_parameters hd hx hp hv hs he
  obtain ⟨ha, hb⟩ := odd_square hu hv he hg hc hN
  have heq : ((4*V - (n+1) : ℕ) : ℤ) = 4*(V:ℤ)-n-1 := by omega
  constructor
  · have h : 2*(n:ℤ) + 1 ≤ ((4*V - (n+1) : ℕ) : ℤ)^2 := by
      rw [heq]
      linarith [sq_nonneg (u-2*v)]
    exact_mod_cast h
  · intro h
    have h' : ((4*V - (n+1) : ℕ) : ℤ)^2 = 2*(n:ℤ) + 1 := by exact_mod_cast h
    rw [heq] at h'
    have hsq : (u-2*v)^2 = 0 := by
      have := sq_nonneg (u-2*v)
      omega
    have hu' : u = 2*v := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have he' : e = 0 := by omega
    have hg' : g = 0 := by omega
    have h1 : 1 ≤ v.toNat := by omega
    have h2 : (n : ℤ) + 4 * (v.toNat : ℤ) = 8 * (v.toNat : ℤ)^2 := by
      rw [Int.toNat_of_nonneg (by omega), hN, hu', he', hg']
      ring
    have h3 : (V : ℤ) = 2 * (v.toNat : ℤ)^2 := by
      rw [Int.toNat_of_nonneg (by omega), hc, hu', he']
      ring
    exact ⟨v.toNat, h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- At contact the cost is exactly 2v². -/
theorem contact {n v : ℕ} (hv : 1 ≤ v) (hn : n + 4*v = 8*v^2) :
    a n = 2*v^2 ∧ (4*a n-(n+1))^2 = 2*n+1 := by
  have hn' : 0 < n := by nlinarith
  have f : feasible n (2*v^2) := by
    rw [show 2*v^2 = (2*v)*v by ring]
    exact construction (g := 0) hv (by omega) (by nlinarith)
  have hu : a n ≤ 2*v^2 := Nat.sInf_le (s := {w | feasible n w}) f
  have hl := (floor_and_rigidity hn' (attained hn')).1
  have hm := Nat.pow_le_pow_left (show 4*a n-(n+1) ≤ 4*v-1 by omega) 2
  have hi : (4*v-1)^2 = 2*n+1 := by
    have t : 4*v-1+1 = 4*v := by omega
    nlinarith [congrArg (fun x : ℕ => x^2) t]
  have h1 : 4*a n-(n+1) = 4*v-1 := by nlinarith
  exact ⟨by omega, by rw [h1, hi]⟩

theorem equality_iff {n : ℕ} (hn : 0 < n) :
    (4*a n-(n+1))^2 = 2*n+1 ↔ ∃ v : ℕ, 1 ≤ v ∧ n + 4*v = 8*v^2 := by
  constructor
  · intro h
    obtain ⟨v,hv,he,_⟩ := (floor_and_rigidity hn (attained hn)).2 h
    exact ⟨v,hv,he⟩
  · rintro ⟨v,hv,he⟩
    exact (contact hv he).2

end LastEven

namespace LastEven

/-- The certificate and the analytic construction together give a strict
bound. A parity conclusion alone would not suffice for the product formula. -/
theorem strict_cost {n : ℕ} (hn : 343 ≤ n) : (4*a n-(n+1))^2 < 4*n :=
  check_sound witnesses covered hn

theorem vote_adjustment {n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hl : 4*u*v < n+u+2*v+u) (hr : n+u+2*v ≤ 4*u*v+u) :
    feasible n (u*v + (n+u+2*v-4*u*v)) := by
  by_cases h : n+u+2*v ≤ 4*u*v
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    exact construction (g := 4*u*v-(n+u+2*v)) hv (by omega) (by omega)
  exact enlarge hu hv (by omega) (by omega)

end LastEven

namespace LastEven

def searchTop (n : ℕ) : ℕ :=
  let z := (2*n).sqrt
  if 512 ≤ z then z+10+4*(4*z+3).sqrt else 2*z

lemma search_bound {n : ℕ} (hn : 343 ≤ n) : 4*a n ≤ n+1+searchTop n := by
  let z := (2*n).sqrt
  have hl : z*z ≤ 2*n := Nat.sqrt_le _
  have hu : 2*n < (z+1)*(z+1) := Nat.lt_succ_sqrt _
  by_cases h : 512 ≤ z
  · have hh := rounded h hl hu
    have hh' := Nat.sqrt_le_sqrt (disc_bounds hl hu).2.2
    rw [searchTop, ite_eq_left h]
    unfold z at *
    omega
  · have hh := strict_cost hn
    have h0 : 26 ≤ z := by
      by_contra! hz
      nlinarith
    have hi : 4*a n-(n+1) ≤ 2*z := by nlinarith
    rw [searchTop, ite_eq_right h]
    unfold z at *
    omega

end LastEven

/-! ## Every winning election supplies a product bound

For an even district count normalize the smaller size to the actual minimum.
The strict upper bound on n when that size is even matters at m = v.
-/

namespace LastEven

private lemma size_dichotomy {d : ℕ} {xs : List District}
    (hx : ∀ x ∈ xs, admissible d x) :
    (xs.map District.size).sum < (d+1)*xs.length ∨
    ∀ x ∈ xs, x.size = d+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx ⊢
    obtain ⟨_,hs,_⟩ := hx.1
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    rcases ih hx.2 with h | h
    · left; omega
    by_cases he : x.size = d+1
    · exact .inr ⟨he,h⟩
    left
    have ht : xs.map District.size = List.replicate xs.length (d+1) := by
      rw [← List.map_const',List.map_congr_left (f := District.size) (g := fun _ => d+1) h]
    rw [ht,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm xs.length]
    omega

private lemma normalize {d : ℕ} {xs : List District} (hd : 1 ≤ d)
    (hx : ∀ x ∈ xs, admissible d x) (hs : 0 < (xs.map score).sum) :
    ∃ D : ℕ, 1 ≤ D ∧ (∀ x ∈ xs, admissible D x) ∧
      (xs.map District.size).sum < (D+1)*xs.length := by
  rcases size_dichotomy hx with h|h
  · exact ⟨d,hd,hx,h⟩
  have hh : ∀ x ∈ xs, admissible (d+1) x := by
    intro x hx'
    unfold admissible
    exact ⟨(h x hx').ge,by linarith [h x hx'],(hx x hx').2.2⟩
  refine ⟨d+1,by omega,hh,?_⟩
  rcases size_dichotomy hh with he|he
  · exact he
  cases xs with
  | nil => simp at hs
  | cons x xs => have := h x (by simp); have := he x (by simp); omega

private theorem even_product {d n V m : ℕ} {xs : List District} (hd : 1 ≤ d)
    (hx : ∀ x ∈ xs, admissible d x) (hn : (xs.map District.size).sum = n)
    (hv : (xs.map District.votes).sum = V) (hs : 0 < (xs.map score).sum)
    (hm : xs.length = m+m) :
    ∃ u v : ℤ, 1 ≤ u ∧ 1 ≤ v ∧ u*v ≤ (V:ℤ) ∧ (n:ℤ) ≤ 3*u*v-u-2*v+V := by
  obtain ⟨D,hD,hx',hn'⟩ := normalize hd hx hs
  have hk : (xs.length:ℤ) = 2*m := by omega
  have hm' : 1 ≤ (m:ℤ) := by
    by_contra! h
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp at hs
  have hmin : (m:ℤ)+1 ≤ (xs.map nonloss).sum := by
    have := nonloss_bound xs
    omega
  let v : ℤ := D/2+1
  have hv' : 1 ≤ v := by unfold v; omega
  by_cases ho : (D:ℤ) = 2*v-1
  · obtain ⟨h1,h2⟩ := odd_sum ho hx'
    rw [hn,hv,hk] at h2
    rw [hv] at h1
    have ha := mul_le_mul_of_nonneg_left hmin (by omega : 0 ≤ v)
    have hb := mul_le_mul_of_nonneg_left hmin (by omega : 0 ≤ v-1)
    refine ⟨m+1,v,by omega,hv',?_,?_⟩ <;> linarith
  have he : (D:ℤ) = 2*v-2 := by unfold v at *; omega
  have ht : 2 ≤ v := by omega
  obtain ⟨_,h2⟩ := even_sum he hx'
  rw [hv,hk] at h2
  have hc : (n:ℤ) < (2*v-1)*(2*m) := by
    rw [hn] at hn'
    have hh : (n:ℤ) < ((D:ℤ)+1)*xs.length := by exact_mod_cast hn'
    rw [he,hk] at hh
    linarith only [hh]
  have hb := mul_le_mul_of_nonneg_left hmin (by omega : 0 ≤ v-2)
  rcases le_or_gt v (m:ℤ) with h|h
  · refine ⟨m,v,hm',hv',?_,?_⟩ <;> linarith
  · have hh : (m:ℤ)+1 ≤ v := by omega
    refine ⟨m+1,v-1,by omega,by omega,?_,?_⟩ <;> linarith

/-- A pair can be read off even when the given election uses tied districts. -/
theorem election_product {n V : ℕ} (h : feasible n V) :
    ∃ u v : ℤ, 1 ≤ u ∧ 1 ≤ v ∧ u*v ≤ (V:ℤ) ∧ (n:ℤ) ≤ 3*u*v-u-2*v+V := by
  obtain ⟨d,xs,hd,hx,hn,hv,hs⟩ := h
  by_cases he : Even xs.length
  · obtain ⟨m,hm⟩ := he
    exact even_product hd hx hn hv hs hm
  obtain ⟨u,v,e,g,hu,hv',he',hg,_,ht,hN⟩ := odd_parameters hd hx hn hv hs he
  exact ⟨u,v,hu,hv',by omega,by linarith⟩

/-- An incomplete covering and zero-sized factors both fail the certificate test. -/
example : check 343 [(19,5)] = false ∧ fits 343 0 5 = false := by decide +kernel

end LastEven

namespace LastEven.Fixed

/-- Cost for a prescribed count. There are r larger districts among k,
and at least one of the smaller size d. -/
def row (d k r : ℕ) :=
  let t := (d/2+1)*(k/2+1)
  if d%2 = 1 then t + (r-k/2) else if k%2 = 0 then t-1 else t

def cost (n k : ℕ) := row (n/k) k (n%k)

def win (n k V : ℕ) : Prop :=
  ∃ (d : ℕ) (xs : List District), 1 ≤ d ∧ (∀ x ∈ xs, admissible d x) ∧
    (xs.map District.size).sum = n ∧ (xs.map District.votes).sum = V ∧
    0 < (xs.map score).sum ∧ xs.length = k

private lemma size_lo {d : ℕ} {xs : List District}
    (hx : ∀ x ∈ xs, admissible d x) : d*xs.length ≤ (xs.map District.size).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    rw [List.length_cons, Nat.mul_succ,List.map_cons,List.sum_cons]
    have := hx.1.1
    have := ih hx.2
    omega

/-- The lower bound uses the same local inequalities as the parity cutoff. -/
theorem necessary {n k V : ℕ} (h : win n k V) : 1 ≤ k ∧ k ≤ n ∧ cost n k ≤ V := by
  obtain ⟨d,xs,hd,hx,hn,hv,hs,hk⟩ := h
  obtain ⟨D,hD,ha,hb⟩ := normalize hd hx hs
  have hl := size_lo ha
  rw [hn,hk] at hb hl
  rw [Nat.add_mul,Nat.one_mul] at hb
  have hk0 : 1 ≤ k := by omega
  have hk1 := (Nat.le_mul_of_pos_left k hD).trans hl
  have hq : n/k = D := Nat.div_eq_of_lt_le hl (by simpa only [Nat.add_mul,Nat.one_mul] using hb)
  refine ⟨hk0,hk1,?_⟩
  rw [cost,hq]
  let m := k/2
  let v := D/2+1
  let r := n%k
  have hn' : n = D*k+r := by
    have := Nat.div_add_mod n k
    rw [hq,Nat.mul_comm] at this
    exact this.symm
  have hr : (n:ℤ) = D*(k:ℤ)+r := by exact_mod_cast hn'
  have hv0 : (1:ℤ) ≤ v := by unfold v; omega
  have hg := nonloss_bound xs
  rw [hk] at hg
  have hmin : (m:ℤ)+1 ≤ (xs.map nonloss).sum := by unfold m; omega
  change (if D%2 = 1 then v*(m+1)+(r-m) else
    if k%2 = 0 then v*(m+1)-1 else v*(m+1)) ≤ V
  split
  · rename_i ho
    have HD : (D:ℤ) = 2*(v:ℤ)-1 := by unfold v; omega
    obtain ⟨h1,h2⟩ := odd_sum HD ha
    rw [hn,hv,hk] at h2
    rw [hv] at h1
    have h3 := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (v:ℤ)-1 by omega)
    have h4 := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (v:ℤ) by omega)
    have he : (v:ℤ)*(m+1) + (r:ℤ)-m ≤ V := by
      rw [HD] at hr
      linarith only [h3,h2,hs,hr,show 1 ≤ (xs.map score).sum by omega]
    have h5 : (v:ℤ)*(m+1) ≤ V := h4.trans h1
    rw [show (v:ℤ)*(m+1) = ((v*(m+1):ℕ):ℤ) by push_cast; rfl] at he h5
    omega
  · rename_i ho
    have HD : (D:ℤ) = 2*(v:ℤ)-2 := by unfold v; omega
    obtain ⟨_,h2⟩ := even_sum HD ha
    rw [hv,hk] at h2
    have h3 := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (v:ℤ)-2 by unfold v; omega)
    have he : ((v*(m+1):ℕ):ℤ)+k-2*m-1 ≤ V := by
      push_cast
      linarith only [h2,h3,show 1 ≤ (xs.map score).sum by omega]
    unfold m at *
    split <;> omega

end LastEven.Fixed
