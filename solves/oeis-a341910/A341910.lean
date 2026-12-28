import RankTies

/-!
# Fixed points of Sigrist's A341910

The permutation matches equal ranks within each class. Prove that this is
indeed the lexicographically earliest injection, then apply the tie theorem.
-/

namespace BinaryRanks

variable {f : ℕ → ℕ} {n i x y : ℕ} {r : ℤ}

lemma rank_lt (h : x < y) (hx : f x = i) : rank f x i < rank f y i := by
  apply lt_of_lt_of_le _ (rank_mono f i (show x + 1 ≤ y from h))
  rw [rank_succ, if_pos hx]
  omega

lemma rank_unique (hx : f x = i) (hy : f y = i) (eq : rank f x i = rank f y i) : x = y := by
  rcases lt_trichotomy x y with l | e | h
  · exact ((rank_lt l hx).ne eq).elim
  · exact e
  · exact ((rank_lt h hy).ne eq.symm).elim

lemma rank_hit (hr : 0 ≤ r) (hu : r < rank f n i) :
    ∃ x < n, f x = i ∧ rank f x i = r := by
  induction n with
  | zero => rw [rank_zero] at hu; omega
  | succ n ih =>
    rw [rank_succ] at hu
    by_cases h : r < rank f n i
    · obtain ⟨x, l, eq, u⟩ := ih h
      exact ⟨x, by omega, eq, u⟩
    refine ⟨n, by omega, ?_⟩
    split at hu <;> omega

/-- The two classes correspond in increasing order. -/
def Matches (x y : ℕ) := weight y = runs x ∧ H y (runs x) = G x (runs x)

theorem target (x : ℕ) : ∃ y, Matches x y := by
  have u := rank_lt (Nat.lt_two_pow_self (n := x)) (show runs x = runs x from rfl)
  change G x _ < G _ _ at u
  rw [G_cube, ← H_cube] at u
  obtain ⟨y, _, e, r⟩ := rank_hit (rank_nonneg runs x (runs x)) u
  exact ⟨y, e, r⟩

noncomputable def a (x : ℕ) := Classical.choose (target x)

theorem matches_a (x : ℕ) : Matches x (a x) :=
  Classical.choose_spec (target x)

theorem value_iff : a x = y ↔ Matches x y := by
  constructor
  · rintro rfl
    exact matches_a x
  · intro h
    exact rank_unique (matches_a x).1 h.1 ((matches_a x).2.trans h.2.symm)

theorem permutation : Function.Bijective a := by
  constructor
  · intro x y h
    obtain ⟨wx, rx⟩ := matches_a x
    obtain ⟨wy, ry⟩ := matches_a y
    rw [h, wy] at wx
    rw [h, ← wx] at rx
    exact rank_unique wx.symm rfl (rx.symm.trans ry)
  · intro y
    have u := rank_lt (Nat.lt_two_pow_self (n := y)) (show weight y = weight y from rfl)
    change H y _ < H _ _ at u
    rw [H_cube, ← G_cube] at u
    obtain ⟨x, _, e, r⟩ := rank_hit (rank_nonneg weight y (weight y)) u
    exact ⟨x, value_iff.mpr ⟨e.symm, by rw [e]; exact r.symm⟩⟩

def Admissible (f : ℕ → ℕ) := Function.Injective f ∧ ∀ x, weight (f x) = runs x

/-- Compare sequences at an arbitrary first differing index. -/
def Earliest (f : ℕ → ℕ) := Admissible f ∧ ∀ g, Admissible g → ∀ n,
    (∀ x < n, g x = f x) → f n ≤ g n

theorem first : Earliest a := by
  refine ⟨⟨permutation.1, fun x => (matches_a x).1⟩, ?_⟩
  intro g hg n h
  by_contra! l
  have u := rank_lt l (hg.2 n)
  change H (g n) _ < H (a n) _ at u
  rw [(matches_a n).2] at u
  obtain ⟨x, lt, e, r⟩ := rank_hit (rank_nonneg weight (g n) (runs n)) u
  have eq : a x = g n := value_iff.mpr ⟨(hg.2 n).trans e.symm, by rw [e]; exact r.symm⟩
  exact lt.ne (hg.1 ((h x lt).trans eq))

theorem unique (hf : Earliest f) : f = a := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm (hf.2 a first.1 n (fun x h => (ih x h).symm)) (first.2 f hf.1 n ih)

/-- Sigrist's fixed-point conjecture for A341910, including zero. -/
theorem sigrist (x : ℕ) : a x = x ↔ ∃ k, alternating k = x := by
  rw [value_iff]
  constructor
  · rintro ⟨h, eq⟩
    refine ⟨runs x, (only_alternating x ?_ h.symm).symm⟩
    rw [tie, D, h, eq, sub_self]
  · rintro ⟨k, rfl⟩
    obtain ⟨t, r, w⟩ := alternating_tie k
    have e := w.trans r.symm
    refine ⟨e, ?_⟩
    rw [tie, D, e, sub_eq_zero] at t
    exact t.symm

theorem fixed (hf : Earliest f) (x : ℕ) : f x = x ↔ x ∈ Set.range alternating := by
  rw [unique hf]
  exact sigrist x

end BinaryRanks
