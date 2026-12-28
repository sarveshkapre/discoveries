import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.Duplicate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The five slopes of two greedy decimal walks (A328754, A328753)

After finite irregular prefixes, the smallest unused positive integer
starts each block. The other terms in that block are its successive
multiples. Counting an interval and its dilation cancels every internal
member of a block and yields a density with an explicit error.
-/

namespace LeadingDigit

open Finset Filter Topology
open scoped Classical

variable {d x y z m n : ℕ} {s : List ℕ}

/-- The quotient y/x has first nonzero decimal digit d. The two choices
of where to put the power of ten cover both signs of the exponent. -/
def leads (d x y : ℕ) : Prop :=
  ∃ k : ℕ, (d * x ≤ 10 ^ k * y ∧ 10 ^ k * y < (d + 1) * x) ∨
    (d * x * 10 ^ k ≤ y ∧ y < (d + 1) * x * 10 ^ k)

def eligible (d x : ℕ) (s : List ℕ) (y : ℕ) := 0 < y ∧ y ∉ s ∧ leads d x y

/-- A state stores the current term and all strictly earlier terms. -/
abbrev State := ℕ × List ℕ

noncomputable def pick (d x : ℕ) (s : List ℕ) :=
  if h : ∃ y, eligible d x s y then Nat.find h else 0

lemma extend (hd : 0 < d) (hx : 0 < x) (s : List ℕ) :
    ∃ y, eligible d x s y := by
  have p : 0 < d * x := Nat.mul_pos hd hx
  have q : s.sum < d * x * 10 ^ s.sum :=
    (Nat.lt_pow_self (by decide : 1 < 10)).trans_le (Nat.le_mul_of_pos_left _ p)
  exact ⟨_, by omega, fun h => (not_le.mpr q) (List.le_sum_of_mem h),
    s.sum, Or.inr ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (by rw [add_mul, one_mul]; omega)
      (by positivity)⟩⟩

lemma best (hd : 0 < d) (hx : 0 < x) (s : List ℕ) :
    eligible d x s (pick d x s) ∧ ∀ y, eligible d x s y → pick d x s ≤ y := by
  have h := extend hd hx s
  rw [pick, dif_pos h]
  exact ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩

lemma chosen (hy : eligible d x s y) (h : ∀ z, eligible d x s z → y ≤ z) :
    pick d x s = y := by
  have e := Exists.intro y hy
  rw [pick, dif_pos e]
  exact le_antisymm (Nat.find_min' e hy) (h _ (Nat.find_spec e))

noncomputable def tick (d : ℕ) (u : State) : State :=
  (pick d u.1 (u.1 :: u.2), u.1 :: u.2)

noncomputable def state (d : ℕ) : ℕ → State
  | 0 => (1, [])
  | n + 1 => tick d (state d n)

/-- One-based indexing as in the two entries. -/
noncomputable def term (d n : ℕ) := (state d (n - 1)).1

theorem state_pos (hd : 0 < d) (n : ℕ) : 0 < (state d n).1 := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact (best hd ih _).1.1

theorem greedy (hd : 0 < d) (n : ℕ) :
    let u := state d n
    eligible d u.1 (u.1 :: u.2) (term d (n + 2)) ∧
      ∀ y, eligible d u.1 (u.1 :: u.2) y → term d (n + 2) ≤ y :=
  best hd (state_pos hd n) _

/-- The invariant at the start of a block. -/
structure Ready (d : ℕ) (u : State) : Prop where
  large : 11 ≤ u.1
  fresh : u.1 ∉ u.2
  zero : 0 ∉ u.2
  full : ∀ v, 0 < v → v < u.1 → v ∈ u.2
  above : ∀ v ∈ u.2, u.1 < v → ∃ w ∈ u.2, v = d * w

/-! ## Short certificates for the irregular initial segments -/

private def small (d x y : ℕ) : Bool :=
  [0, 1, 2, 3].any fun k =>
    decide ((d * x ≤ 10 ^ k * y ∧ 10 ^ k * y < (d + 1) * x) ∨
      (d * x * 10 ^ k ≤ y ∧ y < (d + 1) * x * 10 ^ k))

private lemma small_iff (hd : 1 ≤ d ∧ d ≤ 3)
    (hx : 1 ≤ x ∧ x ≤ 500) (hy : 1 ≤ y ∧ y ≤ 500) :
    small d x y = true ↔ leads d x y := by
  simp only [small, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, _, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    refine ⟨k, ?_, h⟩
    have hk : k < 4 := by
      by_contra! he
      have p : 10000 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide : 0 < 10) he
      have a := Nat.mul_le_mul (show d + 1 ≤ 4 by omega) hx.2
      have b := Nat.le_mul_of_pos_right (10 ^ k) hy.1
      have c := Nat.le_mul_of_pos_left (10 ^ k) (Nat.mul_pos hd.1 hx.1)
      omega
    interval_cases k <;> simp

private def test (d : ℕ) (u : State) (y : ℕ) : Bool :=
  let seen := u.1 :: u.2
  decide (1 ≤ u.1 ∧ u.1 ≤ 500) && decide (1 ≤ y ∧ y ≤ 500) &&
    !(seen.contains y) && small d u.1 y &&
    (List.range y).all (fun z => z == 0 || !(small d u.1 z) || seen.contains z)

private lemma test_sound (hd : 1 ≤ d ∧ d ≤ 3) {u : State} (h : test d u y = true) :
    tick d u = (y, u.1 :: u.2) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hx, hy⟩, hn⟩, he⟩, hz⟩ := h
  refine Prod.ext (chosen ⟨hy.1, fun h => by simp [h] at hn, (small_iff hd hx hy).mp he⟩ ?_) rfl
  rintro z ⟨hp, hne, hl⟩
  by_contra! hlt
  have q := (small_iff hd hx ⟨hp, by omega⟩).mpr hl
  rcases hz z hlt with (h | h) | h
  · omega
  · simp [h] at q
  · exact hne h

private def audit (d : ℕ) : State → List ℕ → Bool
  | _, [] => true
  | u, y :: ys => test d u y && audit d (y, u.1 :: u.2) ys

private def endState : State → List ℕ → State
  | u, [] => u
  | u, y :: ys => endState (y, u.1 :: u.2) ys

private lemma audit_sound (hd : 1 ≤ d ∧ d ≤ 3) (xs : List ℕ)
    (h : audit d (state d n) xs = true) :
    state d (n + xs.length) = endState (state d n) xs := by
  induction xs generalizing n with
  | nil => simp [endState]
  | cons y ys ih =>
    rw [audit, Bool.and_eq_true] at h
    have e : state d (n + 1) = (y, (state d n).1 :: (state d n).2) :=
      test_sound hd h.1
    rw [List.length_cons, show n + (ys.length + 1) = n + 1 + ys.length by omega,
      endState, ← e]
    exact ih (by rw [e]; exact h.2)

private def readyTest (d : ℕ) (u : State) : Bool :=
  decide (11 ≤ u.1) && !(u.2.contains u.1) && !(u.2.contains 0) &&
    (List.range u.1).all (fun v => v == 0 || u.2.contains v) &&
    u.2.all (fun v => decide (v ≤ u.1) || (u.2.contains (v / d) && v == d * (v / d)))

private lemma ready_sound {u : State} (h : readyTest d u = true) : Ready d u := by
  simp only [readyTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hm, hn⟩, hz⟩, ha⟩, hb⟩ := h
  refine ⟨hm, fun h => by simp [h] at hn, fun h => by simp [h] at hz, ?_, ?_⟩
  · intro v hv hlt
    exact (ha v hlt).resolve_left hv.ne'
  · intro v hv hlt
    exact ⟨v / d, (hb v hv).resolve_left (not_le.mpr hlt)⟩

private lemma certify (hd : 1 ≤ d ∧ d ≤ 3) (xs : List ℕ)
    (ha : audit d (1, []) xs = true)
    (hr : readyTest d (endState (1, []) xs) = true) :
    Ready d (state d xs.length) := by
  have h := audit_sound (n := 0) hd xs ha
  rw [Nat.zero_add] at h
  rw [h]
  exact ready_sound hr

private def prefix2 : List ℕ :=
  [ 2, 4, 8, 16, 32, 7, 14, 3, 6, 12, 24, 5, 10, 20, 40, 9,
    18, 36, 72, 15, 30, 60, 13, 26, 52, 11, 22, 44, 88, 19, 38, 76,
    17, 34, 68, 136, 28, 56, 112, 23, 46, 92, 21, 42, 84, 25 ]

theorem start2 : Ready 2 (state 2 46) := by
  apply certify (d := 2) (by decide) prefix2 <;> decide +kernel

private def prefix3 : List ℕ :=
  [ 3, 9, 27, 10, 30, 11, 4, 12, 36, 13, 5, 15, 45, 14, 42, 16,
    6, 2, 7, 21, 8, 24, 72, 22, 66, 20, 60, 18, 54, 17, 51, 19,
    57, 171, 52, 156, 47, 141, 43, 129, 39, 117, 37, 111, 34, 102, 31, 93,
    28, 84, 26, 78, 25, 75, 23, 69, 207, 63, 189, 58, 174, 53, 159, 48,
    144, 44, 132, 40, 120, 38, 114, 35, 105, 32, 96, 29, 87, 33, 99, 297,
    90, 270, 81, 243, 73, 219, 67, 201, 61, 183, 55, 165, 50, 150, 46, 138,
    49, 147, 56, 168, 59, 177, 62, 186, 64, 192, 65, 195, 68, 204, 70, 210,
    71, 213, 74, 222, 76, 228, 77, 231, 79, 237, 80, 240, 82, 246, 83, 249,
    85, 255, 86, 258, 88, 264, 89, 267, 91, 273, 92, 276, 94, 282, 95, 285,
    97, 291, 98, 294, 100, 300, 101, 303, 103, 41, 123, 369, 112, 336, 104, 312,
    106, 318, 107, 321, 108, 324, 109, 327, 110, 330, 113 ]

theorem start3 : Ready 3 (state 3 171) := by
  apply certify (d := 3) (by decide) prefix3 <;> decide +kernel

/-! ## From one least missing value to the next -/

private lemma jump (hd : 0 < d) (hx : 0 < x) (hs : (d + 1) * x ≤ 10 * m)
    (full : ∀ z, 0 < z → z < m → z ∈ s) (fresh : d * x ∉ s) :
    pick d x s = d * x := by
  refine chosen ⟨Nat.mul_pos hd hx, fresh, 0, Or.inl ?_⟩ ?_
  · rw [pow_zero, one_mul, add_mul, one_mul]
    omega
  rintro z ⟨hz, hn, k, h | h⟩
  · by_cases e : k = 0
    · simpa [e] using h.1
    have l : 10 * z ≤ 10 ^ k * z :=
      Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k by omega))
    exact False.elim (hn (full z hz (by omega)))
  · exact (Nat.le_mul_of_pos_right _ (by positivity)).trans h.1

private lemma restart (hd : d = 2 ∨ d = 3)
    (hm : 11 ≤ m) (hx : 0 < x) (hz : 0 ∉ s)
    (full : ∀ v, 0 < v → v ≤ m → v ∈ s)
    (above : ∀ v ∈ s, m < v → ∃ w ∈ s, v = d * w)
    (back : ∀ z, m < z → z ≤ m + 2 → leads d x z) :
    m < pick d x s ∧ pick d x s ≤ m + 2 ∧ Ready d (pick d x s, s) := by
  let y := pick d x s
  obtain ⟨⟨hy, hn, _⟩, hmin⟩ := best (by omega : 0 < d) hx s
  have lo : m < y := lt_of_not_ge fun h => hn (full _ hy h)
  have small : ∃ z, m < z ∧ z ≤ m + 2 ∧ z ∉ s := by
    by_cases h : m + 1 ∈ s
    · obtain ⟨u, _, hu⟩ := above _ h (by omega)
      refine ⟨m + 2, by omega, le_rfl, fun h' => ?_⟩
      obtain ⟨v, _, hv⟩ := above _ h' (by omega)
      rcases hd with rfl | rfl <;> omega
    · exact ⟨m + 1, by omega, by omega, h⟩
  obtain ⟨z, lz, uz, nz⟩ := small
  have hi : y ≤ m + 2 := (hmin z ⟨by omega, nz, back _ lz uz⟩).trans uz
  refine ⟨lo, hi, ⟨hm.trans lo.le, hn, hz, ?_, ?_⟩⟩
  · intro v hv h
    change v < y at h
    by_cases hl : v ≤ m
    · exact full _ hv hl
    by_contra! hn'
    exact (not_le.mpr h) (hmin v ⟨hv, hn', back _ (by omega) (by omega)⟩)
  · exact fun v hv he => above v hv (lo.trans he)

private lemma fresh_multiple (h : Ready d (m, s)) (hd : 1 < d) (hm : 0 < m) :
    d * m ∉ s := by
  intro hm'
  obtain ⟨w, hw, e⟩ := h.above _ hm' (lt_mul_of_one_lt_left hm hd)
  exact h.fresh ((Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) e).symm ▸ hw)

def width (d : ℕ) := if d = 2 then 3 else 2
def pushed (d m : ℕ) (s : List ℕ) :=
  if d = 2 then 4 * m :: 2 * m :: m :: s else 3 * m :: m :: s

private lemma times_four (h : Ready 2 (m, s)) (hm : 0 < m) : 4 * m ∉ s := by
  intro he
  obtain ⟨w, hw, e⟩ := h.above _ he (show m < 4 * m by omega)
  have : w = 2 * m := by omega
  exact fresh_multiple h (by decide) hm (this ▸ hw)

theorem advance (hd : d = 2 ∨ d = 3) (h : Ready d (state d n)) :
    Ready d (state d (n + width d)) ∧
    (state d n).1 < (state d (n + width d)).1 ∧
    (state d (n + width d)).2 = pushed d (state d n).1 (state d n).2 ∧
    ∀ j < width d, (state d (n + j)).1 = d ^ j * (state d n).1 := by
  obtain ⟨m, s, hs⟩ : ∃ m s, state d n = (m, s) := ⟨_, _, rfl⟩
  rw [hs] at h
  have hm : 11 ≤ m := h.large
  have z : 0 ∉ s := h.zero
  have e : state d (n + 1) = (d * m, m :: s) := by
    rw [state, hs]
    refine Prod.ext (jump (by omega) (by omega) (m := m) ?_ ?_ ?_) rfl
    · rcases hd with rfl | rfl <;> omega
    · exact fun v hv hl => List.mem_cons_of_mem _ (h.full v hv hl)
    · simp only [List.mem_cons]
      have ne := fresh_multiple h (by omega) (by omega)
      exact not_or.mpr ⟨by rcases hd with rfl | rfl <;> omega, ne⟩
  rcases hd with rfl | rfl
  · have e' : state 2 (n + 2) = (4 * m, 2 * m :: m :: s) := by
      rw [state, e]
      have h₄ := times_four h (by omega)
      have step : pick 2 (2 * m) (2 * m :: m :: s) = 2 * (2 * m) := by
        apply jump (m := m) (by decide) (by omega) (by omega)
        · exact fun v hv hl => by simp [h.full v hv hl]
        · simp only [List.mem_cons, show 2 * (2 * m) = 4 * m by omega]
          exact not_or.mpr ⟨by omega, not_or.mpr ⟨by omega, h₄⟩⟩
      simp only [tick, step, show 2 * (2 * m) = 4 * m by omega]
    let t := 4 * m :: 2 * m :: m :: s
    have out := restart (d := 2) (s := t) (x := 4 * m) (Or.inl rfl) hm (by omega)
      (by simp [t, z]; omega)
      (fun v hv hl => by
        rcases hl.eq_or_lt with rfl | hlt
        · simp [t]
        · simp [t, h.full v hv hlt])
      (by
        intro v hv hl
        simp only [t, List.mem_cons] at hv
        rcases hv with rfl | rfl | rfl | hv
        · exact ⟨2 * m, by simp [t], by omega⟩
        · exact ⟨m, by simp [t], rfl⟩
        · omega
        · obtain ⟨w, hw, eq⟩ := h.above v hv hl
          exact ⟨w, by simp [t, hw], eq⟩)
      (fun v hv hv' => ⟨1, Or.inl ⟨by omega, by omega⟩⟩)
    have et : state 2 (n + width 2) = (pick 2 (4 * m) t, t) := by
      change state 2 (n + 2 + 1) = _
      rw [state, e']
      rfl
    rw [et, hs]
    refine ⟨out.2.2, out.1, rfl, ?_⟩
    intro j hj
    change j < 3 at hj
    interval_cases j <;> simp [hs, e, e']
  · let t := 3 * m :: m :: s
    have out := restart (d := 3) (s := t) (x := 3 * m) (Or.inr rfl) hm (by omega)
      (by simp [t, z]; omega)
      (fun v hv hl => by
        rcases hl.eq_or_lt with rfl | hlt
        · simp [t]
        · simp [t, h.full v hv hlt])
      (by
        intro v hv hl
        simp only [t, List.mem_cons] at hv
        rcases hv with rfl | rfl | hv
        · exact ⟨m, by simp [t], rfl⟩
        · omega
        · obtain ⟨w, hw, eq⟩ := h.above v hv hl
          exact ⟨w, by simp [t, hw], eq⟩)
      (fun v hv hv' => ⟨1, Or.inl ⟨by omega, by omega⟩⟩)
    have et : state 3 (n + width 3) = (pick 3 (3 * m) t, t) := by
      change state 3 (n + 1 + 1) = _
      rw [state, e]
      rfl
    rw [et, hs]
    refine ⟨out.2.2, out.1, rfl, ?_⟩
    intro j hj
    change j < 2 at hj
    interval_cases j <;> simp [hs, e]

/-! ## Counting whole blocks below a cutoff -/

variable {a i j t : ℕ}

noncomputable def front (d a i : ℕ) := state d (a + i * width d)
noncomputable def base (d a i : ℕ) := (front d a i).1
noncomputable def past (d a i : ℕ) := (front d a i).2

private theorem front_step (d a i : ℕ) :
    front d a (i + 1) = state d (a + i * width d + width d) := by
  simp [front, add_mul, Nat.add_assoc]

theorem invariant (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a)) (i : ℕ) :
    Ready d (front d a i) := by
  induction i with
  | zero => simpa [front]
  | succ i ih =>
    rw [front_step]
    exact (advance hd ih).1

theorem increasing (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a)) :
    StrictMono (base d a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold base
  rw [front_step]
  exact (advance hd (invariant hd ha i)).2.1

theorem block (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a)) (i : ℕ)
    (hj : j < width d) :
    term d (a + i * width d + j + 1) = d ^ j * base d a i :=
  (advance hd (invariant hd ha i)).2.2.2 _ hj

private def hits (s : List ℕ) (t : ℕ) := (s.toFinset.filter (· ≤ t)).card

private lemma hits_cons (h : m ∉ s) (t : ℕ) :
    hits (m :: s) t = hits s t + (if m ≤ t then 1 else 0) := by
  simp only [hits, List.toFinset_cons, filter_insert]
  split
  · exact card_insert_of_notMem (by simp [h])
  · simp

private lemma all_seen {u : State} (hu : Ready d u) (ht : t < u.1) :
    hits u.2 t = t := by
  have e : u.2.toFinset.filter (· ≤ t) = Icc 1 t := by
    ext x
    simp only [mem_filter, List.mem_toFinset, mem_Icc]
    constructor
    · exact fun ⟨hx, hl⟩ => ⟨Nat.pos_of_ne_zero (by rintro rfl; exact hu.zero hx), hl⟩
    · exact fun ⟨hx, hl⟩ => ⟨hu.full x hx (hl.trans_lt ht), hl⟩
  simp [hits, e, Nat.card_Icc]

/-- Each interior multiple cancels against the preceding term at
the smaller cutoff. Only the first and the hypothetical next term remain. -/
private lemma cancel (hd : d = 2 ∨ d = 3) (h : Ready d (m, s)) (t : ℕ) :
    hits (pushed d m s) t + hits s (t / d) + (if m ≤ t / d ^ width d then 1 else 0) =
    hits (pushed d m s) (t / d) + hits s t + (if m ≤ t then 1 else 0) := by
  have h₁ : m ∉ s := h.fresh
  have hp : 0 < m := lt_of_lt_of_le (by decide : 0 < 11) h.large
  have h₂ : d * m ∉ m :: s := by
    rw [List.mem_cons]
    exact not_or.mpr ⟨(lt_mul_of_one_lt_left hp (by omega : 1 < d)).ne',
      fresh_multiple h (by omega) hp⟩
  rcases hd with rfl | rfl
  · have h₄ : 4 * m ∉ 2 * m :: m :: s := by
      simp [times_four h hp]
      omega
    simp only [pushed, if_true, hits_cons h₄, hits_cons h₂, hits_cons h₁,
      show 2 ^ width 2 = 8 by decide, show 4 * m ≤ t / 2 ↔ m ≤ t / 8 by omega,
      show 2 * m ≤ t / 2 ↔ 4 * m ≤ t by omega, show m ≤ t / 2 ↔ 2 * m ≤ t by omega]
    omega
  · simp only [pushed, show (3 : ℕ) ≠ 2 by decide, if_false,
      hits_cons h₂, hits_cons h₁, show 3 ^ width 3 = 9 by decide,
      show 3 * m ≤ t / 3 ↔ m ≤ t / 9 by omega, show m ≤ t / 3 ↔ 3 * m ≤ t by omega]
    omega

/-- Number of block starts in the first i blocks with value at most t. -/
private noncomputable def rank (d a i t : ℕ) :=
  ∑ j ∈ range i, if base d a j ≤ t then 1 else 0

private lemma telescope (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a)) (i t : ℕ) :
    hits (past d a i) t + hits (past d a 0) (t / d) + rank d a i (t / d ^ width d) =
    hits (past d a i) (t / d) + hits (past d a 0) t + rank d a i t := by
  induction i with
  | zero => simp [rank, add_comm]
  | succ i ih =>
    have h := advance hd (invariant hd ha i)
    have e : past d a (i + 1) = pushed d (base d a i) (past d a i) := by
      rw [past, front_step]
      exact h.2.2.1
    have r : Ready d (base d a i, past d a i) := invariant hd ha i
    have z := cancel hd r t
    unfold rank at *
    rw [e, sum_range_succ, sum_range_succ]
    omega

private noncomputable def density (d : ℕ) : ℝ := if d = 2 then 4 / 7 else 3 / 4

private noncomputable def err (d a i t : ℕ) := (rank d a i t : ℝ) - density d * t

private noncomputable def allowance (d a : ℕ) : ℝ :=
  (past d a 0).toFinset.card + 2

private lemma one_level (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a))
    (ht : t < base d a i) :
    |err d a i t| ≤ |err d a i (t / d ^ width d)| + allowance d a := by
  let u := t / d ^ width d
  have eq := telescope hd ha i t
  have H : Ready d (base d a i, past d a i) := invariant hd ha i
  have filled (v : ℕ) (hv : v < base d a i) : hits (past d a i) v = v := all_seen H hv
  rw [filled _ ht, filled _
    ((Nat.div_le_self t d).trans_lt ht)] at eq
  have le (v : ℕ) : hits (past d a 0) v ≤ (past d a 0).toFinset.card :=
    card_filter_le _ _
  have e : |err d a i t - err d a i u| ≤ allowance d a := by
    have a₁ := le t
    have a₂ := le (t / d)
    unfold err allowance
    rw [abs_le]
    unfold u
    rcases hd with rfl | rfl
    · simp only [show 2 ^ width 2 = 8 by decide] at eq ⊢
      have l : 7 * rank 2 a i t + 4 * (t / 8) ≤ 7 * rank 2 a i (t / 8) + 4 * t +
          7 * ((past 2 a 0).toFinset.card + 2) := by omega
      have r : 7 * rank 2 a i (t / 8) + 4 * t ≤ 7 * rank 2 a i t + 4 * (t / 8) +
          7 * ((past 2 a 0).toFinset.card + 2) := by omega
      generalize t / 8 = v at l r ⊢
      rify at l r
      simp [density]
      constructor <;> linarith only [l, r]
    · simp only [show 3 ^ width 3 = 9 by decide] at eq ⊢
      have l : 4 * rank 3 a i t + 3 * (t / 9) ≤ 4 * rank 3 a i (t / 9) + 3 * t +
          4 * ((past 3 a 0).toFinset.card + 2) := by omega
      have r : 4 * rank 3 a i (t / 9) + 3 * t ≤ 4 * rank 3 a i t + 3 * (t / 9) +
          4 * ((past 3 a 0).toFinset.card + 2) := by omega
      generalize t / 9 = v at l r ⊢
      rify at l r
      simp [density]
      constructor <;> linarith only [l, r]
  change |err d a i t| ≤ |err d a i u| + _
  obtain ⟨l, r⟩ := abs_le.mp e
  rw [abs_le]
  exact ⟨by linarith [neg_le_abs (err d a i u)], by linarith [le_abs_self (err d a i u)]⟩

private lemma error (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a))
    (ht : t < base d a i) :
    |err d a i t| ≤ 2 * allowance d a * √(t : ℝ) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t = 0
    · subst t
      have r : rank d a i 0 = 0 := by
        refine sum_eq_zero fun j _ => if_neg ?_
        have : 11 ≤ base d a j := (invariant hd ha j).large
        omega
      simp [err, r]
    let u := t / d ^ width d
    have hu : 4 * u ≤ t := by
      rcases hd with rfl | rfl
      · change 4 * (t / 8) ≤ t
        omega
      · change 4 * (t / 9) ≤ t
        omega
    have hu' : 4 * (u : ℝ) ≤ t := by exact_mod_cast hu
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hl : 2 * √(u : ℝ) ≤ √(t : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg u), Real.sq_sqrt (Nat.cast_nonneg t),
        Real.sqrt_nonneg (t : ℝ)]
    have ho : 1 ≤ √(t : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg t), Real.sqrt_nonneg (t : ℝ)]
    have cp : 0 ≤ allowance d a := by unfold allowance; positivity
    apply (one_level hd ha ht).trans
    change |err d a i u| + _ ≤ _
    linarith only [ih u (by omega) (by omega), mul_le_mul_of_nonneg_left hl cp,
      mul_le_mul_of_nonneg_left ho cp]

/-! ## Slopes and exhaustiveness -/

private noncomputable def cutoff (d a i : ℕ) := base d a i - 1

private lemma grows (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a)) :
    Tendsto (fun i => (cutoff d a i : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    ((tendsto_sub_atTop_nat 1).comp (increasing hd ha).tendsto_atTop)

private lemma frequency (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a)) :
    Tendsto (fun i : ℕ => (i : ℝ) / cutoff d a i) atTop (𝓝 (density d)) := by
  have h := Real.tendsto_sqrt_atTop.comp (grows hd ha)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (h.const_div_atTop (2 * allowance d a))
  refine Eventually.of_forall fun i => ?_
  let v := cutoff d a i
  have hv : 11 ≤ base d a i := (invariant hd ha i).large
  have he : v < base d a i := by unfold v cutoff; omega
  have vp : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by unfold v cutoff; omega)
  have count : rank d a i v = i := by
    unfold rank
    rw [sum_congr rfl (g := fun _ => 1) (by
      intro j hj
      have hj' := increasing hd ha (mem_range.mp hj)
      exact if_pos (by unfold v cutoff; omega))]
    simp
  have bound := error hd ha he
  unfold err at bound
  rw [count] at bound
  rw [Real.dist_eq]
  change |(i : ℝ) / v - density d| ≤ 2 * allowance d a / √(v : ℝ)
  rw [div_sub' vp.ne', abs_div, abs_of_pos vp, div_le_div_iff₀ vp (by positivity)]
  rw [mul_comm (v : ℝ) (density d)]
  apply (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)).trans
  rw [mul_assoc, Real.mul_self_sqrt vp.le]

noncomputable def ratio (d n : ℕ) := (term d n : ℝ) / n

private lemma width_pos (d : ℕ) : 0 < width d := by unfold width; split <;> decide

private theorem slope (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a))
    (hj : j < width d) :
    Tendsto (fun i => ratio d (a + i * width d + j + 1)) atTop
      (𝓝 ((d : ℝ) ^ j / (density d * width d))) := by
  have g := grows hd ha
  have num := ((g.const_div_atTop 1).const_add 1).const_mul ((d : ℝ) ^ j)
  have den := ((frequency hd ha).mul_const (width d : ℝ)).add
    (g.const_div_atTop ((a : ℝ) + j + 1))
  have pos : 0 < density d := by unfold density; split <;> norm_num
  have w := width_pos d
  have h := num.div den (by simp only [add_zero]; positivity)
  simp only [add_zero, mul_one] at h
  apply h.congr'
  refine Eventually.of_forall fun i => ?_
  have big : 11 ≤ base d a i := (invariant hd ha i).large
  have v : (base d a i : ℝ) = cutoff d a i + (1 : ℝ) := by
    exact_mod_cast (show base d a i = cutoff d a i + 1 by unfold cutoff; omega)
  have hpos : 0 < (cutoff d a i : ℝ) := by
    exact_mod_cast (show 0 < cutoff d a i by unfold cutoff; omega)
  simp only [Pi.div_apply]
  rw [ratio, block hd ha i hj]
  push_cast
  rw [v]
  field_simp
  ring

/-- Subsequential limit of a(n)/n along a strictly increasing sequence of indices. -/
def limitPoint (d : ℕ) (x : ℝ) : Prop :=
  ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (fun i => ratio d (u i)) atTop (𝓝 x)

private theorem points (hd : d = 2 ∨ d = 3) (ha : Ready d (state d a)) (x : ℝ) :
    limitPoint d x ↔ ∃ j < width d, x = (d : ℝ) ^ j / (density d * width d) := by
  have hw := width_pos d
  constructor
  · rintro ⟨u, hu, hx⟩
    let r (i : ℕ) : Fin (width d) :=
      ⟨(u i - (a + 1)) % width d, Nat.mod_lt _ hw⟩
    let q (i : ℕ) := (u i - (a + 1)) / width d
    obtain ⟨j, hj⟩ := Finite.exists_infinite_fiber r
    have hq : Tendsto q atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [hu.tendsto_atTop.eventually (eventually_ge_atTop
        (a + 1 + b * width d))] with i hi
      exact (Nat.le_div_iff_mul_le hw).mpr (by omega)
    refine ⟨j.val, j.isLt, tendsto_nhds_unique_of_frequently_eq hx
      ((slope hd ha j.isLt).comp hq) ?_⟩
    refine frequently_atTop.2 fun b => ?_
    obtain ⟨k, hk, hbk⟩ := (Set.infinite_coe_iff.mp hj).exists_gt (b + a)
    refine ⟨k, by omega, ?_⟩
    have hk' : r k = j := hk
    have hr : (u k - (a + 1)) % width d = j.val := congrArg Fin.val hk'
    have hu' : k ≤ u k := hu.id_le k
    have h := Nat.div_add_mod (u k - (a + 1)) (width d)
    rw [mul_comm] at h
    change ratio d (u k) = ratio d (a + q k * width d + j.val + 1)
    exact congrArg (ratio d) (by unfold q; omega)
  · rintro ⟨j, hj, rfl⟩
    refine ⟨fun i => a + i * width d + j + 1, ?_, slope hd ha hj⟩
    apply strictMono_nat_of_lt_succ
    intro i
    rw [Nat.succ_mul]
    omega

/-- Sigrist's three limit points in A328753. -/
theorem digit_two (x : ℝ) :
    limitPoint 2 x ↔ x = 7 / 12 ∨ x = 7 / 6 ∨ x = 7 / 3 := by
  rw [points (Or.inl rfl) start2 x]
  rw [show width 2 = 3 by decide, Nat.exists_lt_succ_right (n := 2),
    Nat.exists_lt_succ_right (n := 1), Nat.exists_lt_succ_right (n := 0)]
  norm_num [density, or_assoc]

/-- Sigrist's two limit points in A328754. -/
theorem digit_three (x : ℝ) : limitPoint 3 x ↔ x = 2 / 3 ∨ x = 2 := by
  rw [points (Or.inr rfl) start3 x]
  rw [show width 3 = 2 by decide, Nat.exists_lt_succ_right (n := 1),
    Nat.exists_lt_succ_right (n := 0)]
  norm_num [density]

end LeadingDigit
