module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stable tails in the square tiling triangle

We count each tile-size list once, as in Christopher Hunt Gribble's A226912.
The unit tiles are implicit. A placement of the nonunit squares determines
all remaining unit cells. We prove a stronger sufficient packing criterion
using shelves in decreasing order of side length.
-/

namespace SquareLists

structure Tile where
  side : ℕ
  x : ℕ
  y : ℕ

def inside (w h : ℕ) (s : Tile) : Prop := s.x + s.side ≤ w ∧ s.y + s.side ≤ h

def separate (s t : Tile) : Prop :=
  s.x + s.side ≤ t.x ∨ t.x + t.side ≤ s.x ∨
  s.y + s.side ≤ t.y ∨ t.y + t.side ≤ s.y

/-- Integer coordinates, nonoverlap and the prescribed list of side lengths. -/
def fits (w h : ℕ) (xs : List ℕ) : Prop :=
  ∃ ts : List Tile, ts.map Tile.side = xs ∧ (∀ t ∈ ts, inside w h t) ∧ ts.Pairwise separate

private def move (x y : ℕ) (t : Tile) : Tile := ⟨t.side, t.x + x, t.y + y⟩

private theorem shift {ts : List Tile} (ht : ts.Pairwise separate) (x y : ℕ) :
    (ts.map (move x y)).Pairwise separate := by
  rw [List.pairwise_map]
  apply ht.imp
  intro a b h
  simp only [separate, move] at *
  omega

private theorem row {xs : List ℕ} {w h : ℕ} (hw : xs.sum ≤ w) (hh : ∀ a ∈ xs, a ≤ h) :
    fits w h xs := by
  induction xs generalizing w with
  | nil => exact ⟨[], by simp⟩
  | cons a xs ih =>
    rw [List.forall_mem_cons] at hh
    rw [List.sum_cons] at hw
    obtain ⟨ts, eq, ht, hp⟩ := ih (w := w - a) (by omega) hh.2
    refine ⟨⟨a, 0, 0⟩ :: ts.map (move a 0), ?_, ?_, ?_⟩
    · rw [List.map_cons, List.map_map, ← eq]
      rfl
    · rw [List.forall_mem_cons]
      refine ⟨by simp [inside, hh.1]; omega, ?_⟩
      intro t hm
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      have hu' := ht u hu
      simp only [inside, move] at *
      omega
    · rw [List.pairwise_cons]
      refine ⟨?_, shift hp a 0⟩
      intro t hm
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
      exact Or.inl (by simp [move])

private theorem stack {w h a : ℕ} {xs ys : List ℕ} (ha : a ≤ h)
    (hx : fits w a xs) (hy : fits w (h - a) ys) : fits w h (xs ++ ys) := by
  obtain ⟨ps, ep, hp, pp⟩ := hx
  obtain ⟨qs, eq, hq, pq⟩ := hy
  refine ⟨ps ++ qs.map (move 0 a), ?_, ?_, ?_⟩
  · rw [List.map_append, List.map_map, ep, ← eq]
    rfl
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ⟨(hp t ht).1, (hp t ht).2.trans ha⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have hu' := hq u hu
    simp only [inside, move] at *
    omega
  · rw [List.pairwise_append]
    refine ⟨pp, shift pq 0 a, ?_⟩
    intro p hpm q hqm
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hqm
    exact .inr (.inr (.inl ((hp p hpm).2.trans (Nat.le_add_left _ _))))

/-- Choose the longest prefix fitting in the remaining horizontal space. -/
private theorem cut (xs : List ℕ) (r : ℕ) :
    xs.sum ≤ r ∨ ∃ (us : List ℕ) (b : ℕ) (ys : List ℕ),
      xs = us ++ b :: ys ∧ us.sum ≤ r ∧ r < us.sum + b := by
  induction xs generalizing r with
  | nil => left; simp
  | cons x xs ih =>
    by_cases hx : x ≤ r
    · rcases ih (r - x) with h | ⟨us, b, ys, h, h1, h2⟩
      · left
        rw [List.sum_cons]
        omega
      exact .inr ⟨x :: us, b, ys, by simp [h, List.sum_cons]; omega⟩
    · exact .inr ⟨[], x, xs, by simp; omega⟩

private abbrev desc (xs : List ℕ) := xs.Pairwise (· ≥ ·)

/-- If a whole list fails to fit, the greedy first shelf leaves
a nonempty list which cannot fit in the remaining height. -/
private theorem next {n h a : ℕ} {xs : List ℕ}
    (hs : desc (a :: xs)) (hw : a < n) (ha : a ≤ h)
    (hf : ¬ fits (n - 1) h (a :: xs)) :
    ∃ (us : List ℕ) (b : ℕ) (ys : List ℕ), xs = us ++ b :: ys ∧
      n ≤ a + us.sum + b ∧ ¬ fits (n - 1) (h - a) (b :: ys) := by
  have tall := (List.pairwise_cons.mp hs).1
  rcases cut xs (n - 1 - a) with all | ⟨us, b, ys, rfl, h1, h2⟩
  · refine (hf (row (by rw [List.sum_cons]; omega) ?_)).elim
    exact List.forall_mem_cons.mpr ⟨ha, fun i hi => (tall i hi).trans ha⟩
  refine ⟨us, b, ys, rfl, by omega, fun rest => hf (stack (xs := a :: us) ha ?_ rest)⟩
  apply row (by rw [List.sum_cons]; omega)
  exact List.forall_mem_cons.mpr ⟨le_rfl, fun i hi => tall i (List.mem_append_left _ hi)⟩

/-- Replacing s² unit tiles by one square loses s²−1 parts. -/
def deficit : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ)^2 - 1 + deficit xs

private theorem deficit_append (xs ys : List ℕ) :
    deficit (xs ++ ys) = deficit xs + deficit ys := by
  induction xs with
  | nil => simp [deficit]
  | cons x xs ih => simp [deficit, ih, add_assoc]

private theorem charge {q : ℕ} {xs : List ℕ} (hq : 2 ≤ q)
    (h : ∀ x ∈ xs, q ≤ x) :
    (2 * (q : ℤ) - 1) * xs.sum ≤ 2 * deficit xs := by
  induction xs with
  | nil => simp [deficit]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    have step : (2 * (q : ℤ) - 1) * x ≤ 2 * ((x : ℤ)^2 - 1) := by
      nlinarith [h.1, show (2 : ℤ) ≤ x by omega]
    rw [List.sum_cons, Nat.cast_add, deficit]
    linarith [ih h.2]

private theorem nonneg {xs : List ℕ} (h : ∀ x ∈ xs, 2 ≤ x) :
    0 ≤ deficit xs := by
  have := charge (q := 2) le_rfl h
  omega

private theorem prefix_facts {a b : ℕ} {us ys : List ℕ}
    (hs : desc (a :: (us ++ b :: ys))) (hu : ∀ x ∈ us ++ b :: ys, 2 ≤ x) :
    b ≤ a ∧ 2 ≤ b ∧ (∀ x ∈ us, b ≤ x) ∧ desc (b :: ys) ∧ ∀ y ∈ ys, 2 ≤ y := by
  rw [List.forall_mem_append, List.forall_mem_cons] at hu
  obtain ⟨h, hs'⟩ := List.pairwise_cons.mp hs
  obtain ⟨_, hb, hp⟩ := List.pairwise_append.mp hs'
  exact ⟨h b (by simp), hu.2.1, fun x hx => hp x hx b (by simp), hb, hu.2.2⟩

/-- If a shelf led by a ends before b, charge its other tiles and b
itself at least three quarters of b times the available width. -/
private theorem shelf {n a b : ℕ} {us : List ℕ}
    (hw : n ≤ a + us.sum + b) (hb : 2 ≤ b) (hu : ∀ x ∈ us, b ≤ x) :
    3 * ((n : ℤ) - a) * b ≤ 4 * (deficit us + (b : ℤ)^2 - 1) := by
  have h1 := charge hb hu
  have h2 : (n : ℤ) - a ≤ us.sum + (b : ℤ) := by omega
  have h3 : (2 : ℤ) ≤ b := by omega
  have h4 : (0 : ℤ) ≤ us.sum := by omega
  nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ b by omega),
    mul_nonneg (sub_nonneg.mpr h3) h4]

/-- Induction on remaining height, after the first square of a shelf. -/
private theorem tail_bound {n h a : ℕ} {xs : List ℕ} (hs : desc (a :: xs))
    (hu : ∀ x ∈ xs, 2 ≤ x) (_ha : 2 ≤ a) (hw : a < n)
    (hf : ¬ fits (n - 1) h (a :: xs)) :
    3 * ((n : ℤ) - a) * (h + 1 - (a : ℤ)) ≤ 4 * deficit xs := by
  have hna : 0 ≤ (n : ℤ) - a := by omega
  by_cases hh : a ≤ h
  · obtain ⟨us, b, ys, rfl, hc, hr⟩ := next hs hw hh hf
    obtain ⟨hba, hb, hbu, hys, hy⟩ := prefix_facts hs hu
    have rowCost := shelf hc hb hbu
    have ih := tail_bound hys hy hb (by omega) hr
    rw [Nat.cast_sub hh] at ih
    rw [deficit_append, deficit]
    by_cases hm : (h : ℤ) - a + 1 - b ≤ 0
    · linarith [nonneg hy, mul_nonpos_of_nonneg_of_nonpos hna hm]
    · have h0 : 0 ≤ (a : ℤ) - b := by omega
      linarith [mul_nonneg h0 (le_of_not_ge hm)]
  · have hm : (h : ℤ) + 1 - a ≤ 0 := by omega
    linarith [nonneg hu, mul_nonpos_of_nonneg_of_nonpos hna hm]
termination_by h
decreasing_by omega

private def extra (n a b : ℤ) : ℤ :=
  max (b^2 - 1) (max (((2*b - 1)*(n-a-b) + 1) / 2) (if 3 ≤ n-a-b then 6 else 0))

private theorem extra_bound {n a b : ℕ} {us : List ℕ}
    (hw : n ≤ a + us.sum + b) (h : a + b < n) (hb : 2 ≤ b)
    (hu : ∀ x ∈ us, b ≤ x) : extra n a b ≤ deficit us := by
  have h1 := charge hb hu
  have h2 : (n : ℤ) - a - b ≤ us.sum := by omega
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (b : ℤ) - 1 by omega)
  have hu' : ∀ x ∈ us, 2 ≤ x := fun x hx => hb.trans (hu x hx)
  have h4 : (b : ℤ)^2 - 1 ≤ deficit us := by
    cases us with
    | nil => simp at hw; omega
    | cons x xs =>
      rw [List.forall_mem_cons] at hu hu'
      rw [deficit]
      have hbx : (b : ℤ) ≤ x := by omega
      nlinarith [nonneg hu'.2]
  have h5 : 3 ≤ (n : ℤ) - a - b → 6 ≤ deficit us := by
    intro ht
    have hw' : 3 ≤ us.sum := by omega
    cases us with
    | nil => simp at hw'
    | cons x xs =>
      rw [List.forall_mem_cons] at hu'
      rw [deficit]
      cases xs with
      | nil =>
        simp [deficit] at hw' ⊢
        nlinarith
      | cons y ys =>
        rw [List.forall_mem_cons] at hu'
        rw [deficit]
        have hx : (2 : ℤ) ≤ x := by omega
        have hy : (2 : ℤ) ≤ y := by omega
        nlinarith [nonneg hu'.2.2]
  unfold extra
  have := nonneg hu'
  split_ifs <;> omega

/-- Bound obtained from the first three shelf heights and the remaining height. -/
private def estimate (n a b c : ℤ) : ℤ :=
  a^2 + b^2 + c^2 - 3 + extra n a b + extra n b c +
    max 0 ((3 * (n-c) * (n-a-b-c) + 3) / 4)

private theorem small_check : ∀ n a b c : Fin 13,
    7 ≤ n.val → 2 ≤ c.val → c.val ≤ b.val → b.val ≤ a.val → a.val + b.val < n.val →
    (n.val : ℤ)^2 ≤ 2 * estimate n.val a.val b.val c.val + 4 := by
  decide +kernel

private theorem large_check (n a b c : ℤ) (hn : 13 ≤ n) (hc : 2 ≤ c) :
    n^2 ≤ 2 * estimate n a b c + 4 := by
  have aux (p q : ℤ) : q^2 - 1 ≤ extra n p q ∧
      (2*q - 1)*(n-p-q) ≤ 2 * extra n p q := by
    unfold extra
    omega
  obtain ⟨h1, h2⟩ := aux a b
  have h3 := (aux b c).2
  have h4 : 3 * (n-c) * (n-a-b-c) ≤
      4 * max 0 ((3 * (n-c) * (n-a-b-c) + 3) / 4) := by omega
  have h5 : 0 ≤ 372*n^2 - 4188*n - 7197 := by
    nlinarith [sq_nonneg (n - 13)]
  unfold estimate
  linarith only [hc, h1, h2, h3, h4, h5, sq_nonneg (39*a - 13*b - 12*n + 8),
    sq_nonneg (20*b - 6*n + 17), sq_nonneg (6*c - 2*n - b + 3*a)]

private theorem estimate_bound {n a b c : ℕ} (hn : 7 ≤ n) (hc : 2 ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) (hab : a + b < n) :
    (n : ℤ)^2 ≤ 2 * estimate n a b c + 4 := by
  by_cases h : n < 13
  · exact small_check ⟨n, h⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hn hc hcb hba hab
  exact large_check n a b c (by omega) (by omega)

/-- Every nonincreasing list with twice its deficit plus four strictly
below n² admits an integer packing on the smaller board. -/
theorem pack {n : ℕ} (hn : 7 ≤ n) {xs : List ℕ} (hs : xs.Pairwise (· ≥ ·))
    (hu : ∀ x ∈ xs, 2 ≤ x) (hd : 2 * deficit xs + 4 < (n : ℤ)^2) :
    fits (n - 1) (n - 1) xs := by
  cases xs with
  | nil => exact ⟨[], by simp⟩
  | cons a xs =>
    rw [List.forall_mem_cons] at hu
    rw [deficit] at hd
    have haw : a < n := by
      by_contra! h
      have h' : (n : ℤ) ≤ a := by omega
      nlinarith [nonneg hu.2]
    by_contra hf
    obtain ⟨us, b, ys, rfl, hab', hr⟩ := next hs haw (by omega) hf
    obtain ⟨hba, hb, hbu, hys, hy⟩ := prefix_facts hs hu.2
    rw [deficit_append, deficit] at hd
    have hab : a + b < n := by
      by_contra! h
      have h' : (n : ℤ) ≤ (a : ℤ) + b := by omega
      have hu' : ∀ x ∈ us, 2 ≤ x := fun x hx => hb.trans (hbu x hx)
      nlinarith [sq_nonneg ((a : ℤ) - b), nonneg hu', nonneg hy]
    obtain ⟨vs, c, zs, rfl, hbc', hr'⟩ := next hys (by omega) (by omega) hr
    obtain ⟨hcb, hc, hcv, hzs, hz⟩ := prefix_facts hys hy
    have h1 := extra_bound hab' hab hb hbu
    have h2 := extra_bound hbc' (by omega) hc hcv
    have h3 := tail_bound hzs hz hc (by omega) hr'
    rw [Nat.cast_sub (show b ≤ n - 1 - a by omega), Nat.cast_sub (show a ≤ n - 1 by omega),
        Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h3
    have h4 : max 0 ((3 * ((n : ℤ) - c) * (n - a - b - c : ℤ) + 3) / 4)
        ≤ deficit zs := by
      have h5 : 3 * ((n : ℤ) - c) * (n - a - b - c : ℤ) ≤ 4 * deficit zs := by
        linarith only [h3]
      have := nonneg hz
      omega
    rw [deficit_append, deficit] at hd
    have h6 := estimate_bound hn hc hcb hba hab
    unfold estimate at h6
    linarith only [h1, h2, h4, h6, hd]

/-- Each nonunit list is stored in descending order, with repetition.
Every free lattice cell is tiled by one unit tile. -/
def lists (n k : ℕ) : Set (List ℕ) :=
  {xs | xs.Pairwise (· ≥ ·) ∧ (∀ x ∈ xs, 2 ≤ x) ∧
    deficit xs + k = (n : ℤ)^2 ∧ fits n n xs}

noncomputable def T (n k : ℕ) : ℕ := (lists n k).ncard

private theorem grow {n : ℕ} {xs : List ℕ} (h : fits (n - 1) (n - 1) xs) :
    fits n n xs := by
  obtain ⟨ts, he, hi, hp⟩ := h
  refine ⟨ts, he, ?_, hp⟩
  intro t ht
  exact ⟨(hi t ht).1.trans (Nat.sub_le _ _), (hi t ht).2.trans (Nat.sub_le _ _)⟩

/-- A bijection preserving the entire list of nonunit side lengths. -/
theorem same_lists (n k : ℕ) (hn : 7 ≤ n) (hk : n^2 / 2 + 3 ≤ k) :
    lists n k = lists (n - 1) (k + 1 - 2*n) := by
  have h1 : (n : ℤ)^2 = ((n^2 : ℕ) : ℤ) := by push_cast; rfl
  have h2 : 2 * n ≤ k + 1 := by
    have : 4 * n ≤ n^2 := by nlinarith
    omega
  have shift (x : ℤ) : x + k = (n : ℤ)^2 ↔
      x + ((k + 1 - 2*n : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ)^2 := by
    rw [Nat.cast_sub h2, Nat.cast_sub (show 1 ≤ n by omega)]
    push_cast
    constructor <;> intro h <;> linarith
  ext xs
  constructor
  · rintro ⟨hs, hu, he, _⟩
    exact ⟨hs, hu, (shift _).mp he, pack hn hs hu (by omega)⟩
  · rintro ⟨hs, hu, he, hf⟩
    exact ⟨hs, hu, (shift _).mpr he, grow hf⟩

/-- The OEIS row identity on the entire proposed range, including both endpoints. -/
theorem stable (n k : ℕ) (hn : 7 ≤ n) (hk : n^2 / 2 + 3 ≤ k) :
    T n k = T (n - 1) (k + 1 - 2*n) := by
  unfold T
  rw [same_lists n k hn hk]

private theorem finite_deficit (m : ℕ) :
    {xs : List ℕ | (∀ x ∈ xs, 2 ≤ x) ∧ deficit xs ≤ (m : ℤ)}.Finite := by
  induction m with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    rintro (_ | ⟨x, xs⟩) ⟨h, hd⟩
    · exact rfl
    rw [List.forall_mem_cons] at h
    rw [deficit, Nat.cast_zero] at hd
    have hx : (2 : ℤ) ≤ x := by omega
    exfalso
    nlinarith [nonneg h.2]
  | succ m ih =>
    have hf := (((Finset.range (m + 2)).finite_toSet.prod ih).image
      (fun p : ℕ × List ℕ => p.1 :: p.2)).insert []
    apply hf.subset
    rintro (_ | ⟨x, xs⟩) ⟨h, hd⟩
    · exact Or.inl rfl
    rw [List.forall_mem_cons] at h
    rw [deficit, Nat.cast_succ] at hd
    have hx : (2 : ℤ) ≤ x := by omega
    have hx' : (x : ℤ) ≤ (x : ℤ)^2 - 1 := by nlinarith
    have hy := nonneg h.2
    refine .inr ⟨(x, xs), ⟨?_, h.2, ?_⟩, rfl⟩
    · exact Finset.mem_range.mpr (by dsimp; omega)
    · dsimp
      omega

theorem finite_lists (n k : ℕ) : (lists n k).Finite := by
  apply (finite_deficit (n^2)).subset
  rintro xs ⟨_, hu, h, _⟩
  exact ⟨hu, by push_cast; omega⟩

private theorem two_tiles {a b w : ℕ} (hf : fits w w [a, b]) : a + b ≤ w := by
  obtain ⟨_ | ⟨p, _ | ⟨q, _ | ⟨t, ts⟩⟩⟩, hp, hi, hs⟩ := hf <;>
    simp [inside, separate] at hp hi hs
  omega

private theorem half_identity (n : ℕ) :
    (((n + 1) / 2 : ℕ) : ℤ)^2 + ((n / 2 : ℕ) : ℤ)^2 + ((n^2 / 2 : ℕ) : ℤ) =
      (n : ℤ)^2 := by
  have id : ((n + 1) / 2)^2 + (n/2)^2 + n^2 / 2 = n^2 := by
    let a := (n + 1) / 2
    let b := n / 2
    have h1 : a + b = n := by unfold a b; omega
    have h2 : a = b ∨ a = b + 1 := by unfold a b; omega
    change a^2 + b^2 + n^2 / 2 = n^2
    have h : n^2 ≤ 2*(a^2 + b^2) ∧ 2*(a^2 + b^2) ≤ n^2 + 1 := by
      rw [← h1]
      rcases h2 with h | h <;> rw [h] <;> constructor <;> nlinarith
    omega
  exact_mod_cast id

/-- The immediately preceding entry is strictly different for every n ≥ 7. -/
theorem sharp (n : ℕ) (hn : 7 ≤ n) :
    T (n - 1) (n^2 / 2 + 3 - 2*n) < T n (n^2 / 2 + 2) := by
  apply Set.ncard_lt_ncard _ (finite_lists _ _)
  have h2 : 2 * n ≤ n^2 / 2 + 3 := by
    have : 4*n ≤ n^2 := by nlinarith
    omega
  have sub : lists (n - 1) (n^2 / 2 + 3 - 2*n) ⊆ lists n (n^2 / 2 + 2) := by
    rintro xs ⟨hs, hu, he, hf⟩
    rw [Nat.cast_sub h2, Nat.cast_sub (show 1 ≤ n by omega)] at he
    push_cast at he ⊢
    exact ⟨hs, hu, by push_cast; linarith, grow hf⟩
  apply (Set.ssubset_iff_of_subset sub).mpr
  refine ⟨[(n+1)/2, n/2], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp; omega
  · simp; omega
  · simp only [deficit, Nat.cast_add, Nat.cast_ofNat]
    linarith [half_identity n]
  · apply row <;> simp <;> omega
  · rintro ⟨_, _, _, hf⟩
    have := two_tiles hf
    omega

end SquareLists

/-! ## A band in which the two largest tiles decide packability

For large boards the square completion leaves positive slack of order n².
We exploit it to count every obstruction in a neighborhood of the threshold.
-/

namespace SquareLists

/-- This includes the first unstable diagonal from n = 12, and a full
quadratic band from n = 17. The parameter n refers to a board of side n−1. -/
def band (n : ℕ) (D : ℤ) : Prop :=
  12 ≤ n ∧ (2*D+4 ≤ (n:ℤ)^2+1 ∨ (17 ≤ n ∧ 100*(D+2) < 51*(n:ℤ)^2))

def shortPair (n : ℕ) (xs : List ℕ) : Prop :=
  ∀ a b ys, xs = a :: b :: ys → a+b < n

lemma band.grow {n : ℕ} {D : ℤ} (h : band n D) : band (n+1) D := by
  obtain ⟨hn,h⟩ := h
  refine ⟨by omega, ?_⟩
  push_cast
  rcases h with h | ⟨h1,h2⟩
  · exact .inl (by linarith [Int.natCast_nonneg n])
  · exact .inr ⟨by omega, by linarith [Int.natCast_nonneg n]⟩

lemma band.relax {n : ℕ} {D : ℤ} (h : band n D) : 100*(D+2) < 51*(n:ℤ)^2 := by
  have h1 : (12 : ℤ) ≤ n := by exact_mod_cast h.1
  rcases h.2 with h2 | h2
  · nlinarith
  exact h2.2

private theorem edge_check : ∀ n a b c : Fin 14,
    12 ≤ n.val → 2 ≤ c.val → c.val ≤ b.val → b.val ≤ a.val → a.val + b.val < n.val →
    (n.val : ℤ)^2+1 < 2 * estimate n.val a.val b.val c.val + 4 := by
  decide +kernel

private theorem positive_slack (n a b c : ℤ) (hc : 2 ≤ c) :
    9360 * (estimate n a b c + 2) ≥ 4680*n^2 + 372*n^2 - 4188*n - 7197 := by
  have aux (p q : ℤ) : q^2 - 1 ≤ extra n p q ∧
      (2*q - 1)*(n-p-q) ≤ 2 * extra n p q := by
    unfold extra
    omega
  obtain ⟨h1, h2⟩ := aux a b
  have h3 := (aux b c).2
  have h4 : 3 * (n-c) * (n-a-b-c) ≤
      4 * max 0 ((3 * (n-c) * (n-a-b-c) + 3) / 4) := by omega
  unfold estimate
  linarith only [hc, h1, h2, h3, h4, sq_nonneg (39*a - 13*b - 12*n + 8),
    sq_nonneg (20*b - 6*n + 17), sq_nonneg (6*c - 2*n - b + 3*a)]

private theorem strictly_more {n a b c : ℕ} {D : ℤ} (h : band n D) (hc : 2 ≤ c)
    (hcb : c ≤ b) (hba : b ≤ a) (hab : a + b < n) :
    D < estimate n a b c := by
  have hsl := positive_slack n a b c (by omega)
  rcases h.2 with h0 | ⟨hn,h0⟩
  · by_cases hl : n < 14
    · have hsm := edge_check ⟨n, hl⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ h.1 hc hcb hba hab
      dsimp only at hsm
      linarith
    have hn : 14 ≤ (n:ℤ) := by omega
    have hs : 4680 < 372*(n:ℤ)^2 - 4188*n - 7197 := by nlinarith [sq_nonneg ((n:ℤ)-14)]
    linarith
  · have hn' : 17 ≤ (n:ℤ) := by omega
    have hs : 468*(n:ℤ)^2 < 5*(372*(n:ℤ)^2-4188*n-7197) := by
      nlinarith [sq_nonneg ((n:ℤ)-17)]
    linarith

/-- Separation along one of the two axes is necessary for the first pair. -/
theorem pair_necessary {w : ℕ} {xs : List ℕ} (h : fits w w xs) :
    ∀ a b ys, xs = a :: b :: ys → a+b ≤ w := by
  rintro a b ys rfl
  obtain ⟨_ | ⟨p, _ | ⟨q, ts⟩⟩,hp,hi,hs⟩ := h <;> simp only [List.map_nil, List.map_cons,
    List.cons.injEq, reduceCtorEq] at hp
  · exact hp.2.elim
  have h1 := hi p (by simp)
  have h2 := hi q (by simp)
  have h3 := (List.pairwise_cons.mp hs).1 q (by simp)
  unfold inside at h1 h2
  unfold separate at h3
  omega

/-- Throughout the band a single test of the longest two sides is sufficient. -/
theorem band_criterion {n : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· ≥ ·))
    (hu : ∀ x ∈ xs, 2 ≤ x) (hd : band n (deficit xs)) :
    fits (n - 1) (n - 1) xs ↔ shortPair n xs := by
  have hn := hd.1
  constructor
  · intro h a b ys he
    have := pair_necessary h a b ys he
    omega
  intro hsp
  cases xs with
  | nil => exact ⟨[], by simp⟩
  | cons a xs =>
    rw [List.forall_mem_cons] at hu
    have haw : a < n := by
      by_contra! h
      have h' : (n : ℤ) ≤ a := by omega
      have h2 := hd.relax
      rw [deficit] at h2
      nlinarith [nonneg hu.2, sq_nonneg (n:ℤ)]
    by_contra hf
    obtain ⟨us, b, ys, rfl, hab', hr⟩ := next hs haw (by omega) hf
    obtain ⟨hba, hb, hbu, hys, hy⟩ := prefix_facts hs hu.2
    have hab : a + b < n := by
      cases us with
      | nil => exact hsp a b ys rfl
      | cons x us =>
        have := hbu x (by simp)
        have := hsp a x (us ++ b :: ys) rfl
        omega
    obtain ⟨vs, c, zs, rfl, hbc', hr'⟩ := next hys (by omega) (by omega) hr
    obtain ⟨hcb, hc, hcv, hzs, hz⟩ := prefix_facts hys hy
    have h1 := extra_bound hab' hab hb hbu
    have h2 := extra_bound hbc' (by omega) hc hcv
    have h3 := tail_bound hzs hz hc (by omega) hr'
    rw [Nat.cast_sub (show b ≤ n - 1 - a by omega), Nat.cast_sub (show a ≤ n - 1 by omega),
        Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h3
    have h4 : max 0 ((3 * ((n : ℤ) - c) * (n - a - b - c : ℤ) + 3) / 4)
        ≤ deficit zs := by
      have h5 : 3 * ((n : ℤ) - c) * (n - a - b - c : ℤ) ≤ 4 * deficit zs := by
        linarith only [h3]
      have := nonneg hz
      omega
    have h6 := strictly_more hd hc hcb hba hab
    rw [deficit, deficit_append, deficit, deficit_append, deficit] at h6
    unfold estimate at h6
    linarith only [h1,h2,h4,h6]

/-- The unrestricted family of descending nonunit lists with a prescribed deficit. -/
def parts (D : ℤ) : Set (List ℕ) :=
  {xs | xs.Pairwise (· ≥ ·) ∧ (∀ x ∈ xs, 2 ≤ x) ∧ deficit xs = D}

lemma finite_parts (D : ℤ) : (parts D).Finite := by
  apply (finite_deficit D.toNat).subset
  rintro xs ⟨_,hu,he⟩
  exact ⟨hu, by omega⟩

theorem all_parts {n k : ℕ} (hn : 7 ≤ n) (hk : n^2 / 2 + 3 ≤ k) :
    lists n k = parts ((n:ℤ)^2 - k) := by
  ext xs
  constructor
  · rintro ⟨hs,hu,he,_⟩
    exact ⟨hs,hu,by omega⟩
  · rintro ⟨hs,hu,he⟩
    refine ⟨hs,hu,by omega, grow (pack hn hs hu ?_)⟩
    have : 2*(n^2 / 2) + 1 ≥ n^2 := by omega
    rw [he]
    have ht : (n:ℤ)^2 ≤ 2*((n^2 / 2:ℕ):ℤ)+1 := by exact_mod_cast this
    omega

end SquareLists

/-! ## Shelf facts used for longer row comparisons -/

namespace SquareLists.Shelf

theorem peel {n h a : ℕ} {xs : List ℕ}
    (hs : (a :: xs).Pairwise (· ≥ ·)) (hw : a < n) (ha : a ≤ h)
    (hf : ¬ fits (n - 1) h (a :: xs)) :
    ∃ (us : List ℕ) (b : ℕ) (ys : List ℕ), xs = us ++ b :: ys ∧
      n ≤ a + us.sum + b ∧ ¬ fits (n - 1) (h - a) (b :: ys) :=
  next hs hw ha hf

theorem ordered {a b : ℕ} {us ys : List ℕ}
    (hs : (a :: (us ++ b :: ys)).Pairwise (· ≥ ·)) (hu : ∀ x ∈ us ++ b :: ys, 2 ≤ x) :
    b ≤ a ∧ 2 ≤ b ∧ (∀ x ∈ us, b ≤ x) ∧ (b :: ys).Pairwise (· ≥ ·) ∧
      ∀ y ∈ ys, 2 ≤ y :=
  prefix_facts hs hu

theorem split (xs ys : List ℕ) :
    deficit (xs ++ ys) = deficit xs + deficit ys := deficit_append xs ys

theorem bill {q : ℕ} {xs : List ℕ} (hq : 2 ≤ q) (h : ∀ x ∈ xs, q ≤ x) :
    (2 * (q : ℤ) - 1) * xs.sum ≤ 2 * deficit xs := charge hq h

theorem positive {xs : List ℕ} (h : ∀ x ∈ xs, 2 ≤ x) :
    0 ≤ deficit xs := nonneg h

theorem tail {n h a : ℕ} {xs : List ℕ} (hs : (a :: xs).Pairwise (· ≥ ·))
    (hu : ∀ x ∈ xs, 2 ≤ x) (ha : 2 ≤ a) (hw : a < n)
    (hf : ¬ fits (n - 1) h (a :: xs)) :
    3 * ((n : ℤ) - a) * (h + 1 - (a : ℤ)) ≤ 4 * deficit xs :=
  tail_bound hs hu ha hw hf

end SquareLists.Shelf
