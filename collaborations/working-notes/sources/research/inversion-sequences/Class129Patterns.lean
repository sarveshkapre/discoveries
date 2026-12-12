module

public import Class110
public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace Class129

open Class110 (Avoids Seen)

/-- The published equivalent left pattern set {101, 110, 201}. -/
def leftBad (a b c : ℕ) : Prop :=
  (b < a ∧ a = c) ∨ (a = b ∧ c < a) ∨ (b < c ∧ c < a)

/-- The published equivalent right pattern set {110, 120, 210}. -/
def rightBad (a b c : ℕ) : Prop :=
  (a = b ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a)

def LeftAdmissible (e : ℕ → ℕ) (n y : ℕ) : Prop :=
  ∀ i j, i < j → j < n →
    (e i = e j → e i ≤ y) ∧ (e j < e i → y ≤ e j ∨ e i < y)

theorem left_succ_iff (e : ℕ → ℕ) (n : ℕ) :
    Avoids leftBad e (n + 1) ↔ Avoids leftBad e n ∧ LeftAdmissible e n (e n) := by
  constructor
  · intro avoids
    refine ⟨fun i j k hij hjk hk => avoids i j k hij hjk (by omega), ?_⟩
    intro i j hij hjn
    have h := avoids i j n hij hjn (by omega)
    unfold leftBad at h
    omega
  · rintro ⟨avoids, admissible⟩ i j k hij hjk hkn
    by_cases last : k = n
    · subst k
      have h := admissible i j hij hjk
      unfold leftBad
      omega
    · exact avoids i j k hij hjk (by omega)

/-- Any new constraint is an equal-pair lower bound or the deletion of
the interval from the appended value to the previous maximum. -/
theorem left_admissible_succ (e : ℕ → ℕ) (n maximum y : ℕ)
    (present : Seen e n maximum) (greatest : ∀ a, Seen e n a → a ≤ maximum) :
    LeftAdmissible e (n + 1) y ↔
      LeftAdmissible e n y ∧ (Seen e n (e n) → e n ≤ y) ∧ (y ≤ e n ∨ maximum < y) := by
  constructor
  · intro h
    refine ⟨fun i j hij hj => h i j hij (by omega), ?_, ?_⟩
    · rintro ⟨i, hi, he⟩
      simpa only [he] using (h i n hi (by omega)).1 he
    · obtain ⟨i, hi, he⟩ := present
      by_cases smaller : y ≤ e n
      · exact .inl smaller
      · right
        by_cases greater : maximum < y
        · exact greater
        · have hdrop : e n < e i := by omega
          have hrestriction := (h i n hi (by omega)).2 hdrop
          omega
  · rintro ⟨h, hequal, hdrop⟩ i j hij hj
    by_cases last : j = n
    · subst j
      have hi := greatest (e i) ⟨i, hij, rfl⟩
      refine ⟨fun he => he ▸ hequal ⟨i, hij, he⟩, fun _ => ?_⟩
      omega
    · exact h i j hij (by omega)

/-- Collapsing zero and one cannot create any of the three forbidden
patterns on the left. -/
theorem leftBad_of_collapse {a b c : ℕ} (hit : leftBad (a - 1) (b - 1) (c - 1)) :
    leftBad a b c := by
  unfold leftBad at hit ⊢
  omega

theorem left_drop_first (e : ℕ → ℕ) (n : ℕ) (avoids : Avoids leftBad e (n + 1)) :
    Avoids leftBad (fun i => e (i + 1) - 1) n := by
  intro i j k hij hjk hk hit
  exact avoids (i + 1) (j + 1) (k + 1) (by omega) (by omega) (by omega)
    (leftBad_of_collapse hit)

def liftEntry (a : ℕ) (raiseZero : Bool) : ℕ :=
  if a = 0 then (if raiseZero then 1 else 0) else a + 1

/-- Lifting zero entries can introduce a forbidden pattern within the
zeros or between a positive entry and two zeros split into zero and one. -/
theorem leftBad_lift_iff (a b c : ℕ) (p q r : Bool) :
    leftBad (liftEntry a p) (liftEntry b q) (liftEntry c r) ↔
      leftBad a b c ∨
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ leftBad (liftEntry 0 p) (liftEntry 0 q) (liftEntry 0 r)) ∨
      (0 < a ∧ b = 0 ∧ c = 0 ∧ q = false ∧ r = true) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    cases p <;> cases q <;> cases r <;> simp [liftEntry, ha, hb, hc, leftBad] <;> omega

theorem rightBad_iff (a b c : ℕ) : rightBad a b c ↔ c < a ∧ c < b := by
  unfold rightBad
  omega

def TwoLarger (e : ℕ → ℕ) (n y : ℕ) : Prop :=
  ∃ i j, i < j ∧ j < n ∧ y < e i ∧ y < e j

theorem right_succ_iff (e : ℕ → ℕ) (n : ℕ) :
    Avoids rightBad e (n + 1) ↔ Avoids rightBad e n ∧ ¬ TwoLarger e n (e n) := by
  constructor
  · intro avoids
    refine ⟨fun i j k hij hjk hk => avoids i j k hij hjk (by omega), ?_⟩
    rintro ⟨i, j, hij, hj, hi, hj'⟩
    exact avoids i j n hij hj (by omega) ((rightBad_iff _ _ _).mpr ⟨hi, hj'⟩)
  · rintro ⟨avoids, permitted⟩ i j k hij hjk hk bad
    by_cases last : k = n
    · subst k
      exact permitted ⟨i, j, hij, hjk, (rightBad_iff _ _ _).mp bad⟩
    · exact avoids i j k hij hjk (by omega) bad

/-- Largest two prefix values, in descending order, with two initial zeros. -/
def topTwo (e : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let (highest, second) := topTwo e n
    (max highest (e n), max second (min highest (e n)))

private theorem one_larger_succ (e : ℕ → ℕ) (n y : ℕ) :
    (∃ i, i < n + 1 ∧ y < e i) ↔ (∃ i, i < n ∧ y < e i) ∨ y < e n := by
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases last : i = n
    · exact .inr (last ▸ h)
    · exact .inl ⟨i, by omega, h⟩
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, h⟩

private theorem two_larger_succ (e : ℕ → ℕ) (n y : ℕ) :
    TwoLarger e (n + 1) y ↔ TwoLarger e n y ∨ ((∃ i, i < n ∧ y < e i) ∧ y < e n) := by
  constructor
  · rintro ⟨i, j, hij, hj, hi, h⟩
    by_cases last : j = n
    · subst j
      exact .inr ⟨⟨i, hij, hi⟩, h⟩
    · exact .inl ⟨i, j, hij, by omega, hi, h⟩
  · rintro (⟨i, j, hij, hj, hi, h⟩ | ⟨⟨i, hi, h⟩, hx⟩)
    · exact ⟨i, j, hij, by omega, hi, h⟩
    · exact ⟨i, n, hi, by omega, h, hx⟩

theorem topTwo_correct (e : ℕ → ℕ) (n y : ℕ) :
    ((∃ i, i < n ∧ y < e i) ↔ y < (topTwo e n).1) ∧
    (TwoLarger e n y ↔ y < (topTwo e n).2) := by
  induction n with
  | zero => simp [topTwo, TwoLarger]
  | succ n ih =>
    obtain ⟨one, two⟩ := ih
    constructor
    · rw [one_larger_succ, one]
      simp only [topTwo]
      omega
    · rw [two_larger_succ, one, two]
      simp only [topTwo]
      omega

theorem right_admissible_iff (e : ℕ → ℕ) (n : ℕ) :
    Avoids rightBad e (n + 1) ↔
      Avoids rightBad e n ∧ (topTwo e n).2 ≤ e n := by
  rw [right_succ_iff, (topTwo_correct e n (e n)).2, Nat.not_lt]

/-- The published formulation of the Class 129 conjecture uses 100 in
place of 101 on the left. -/
def originalLeftBad (a b c : ℕ) : Prop :=
  (b < a ∧ b = c) ∨ (a = b ∧ c < a) ∨ (b < c ∧ c < a)

def OriginalLeftAdmissible (e : ℕ → ℕ) (n y : ℕ) : Prop :=
  ∀ i j, i < j → j < n →
    (e i = e j → e i ≤ y) ∧ (e j < e i → y < e j ∨ e i ≤ y)

theorem originalLeft_succ_iff (e : ℕ → ℕ) (n : ℕ) :
    Avoids originalLeftBad e (n + 1) ↔
      Avoids originalLeftBad e n ∧ OriginalLeftAdmissible e n (e n) := by
  constructor
  · intro avoids
    refine ⟨fun i j k hij hjk hk => avoids i j k hij hjk (by omega), ?_⟩
    intro i j hij hjn
    have h := avoids i j n hij hjn (by omega)
    unfold originalLeftBad at h
    omega
  · rintro ⟨avoids, admissible⟩ i j k hij hjk hkn
    by_cases last : k = n
    · subst k
      have h := admissible i j hij hjk
      unfold originalLeftBad
      omega
    · exact avoids i j k hij hjk (by omega)

/-- The deleted interval has the same length as for the reduced left
class. In the original class its lower endpoint is deleted and the
previous maximum remains available. -/
theorem originalLeft_admissible_succ (e : ℕ → ℕ) (n maximum y : ℕ)
    (present : Seen e n maximum) (greatest : ∀ a, Seen e n a → a ≤ maximum) :
    OriginalLeftAdmissible e (n + 1) y ↔
      OriginalLeftAdmissible e n y ∧ (Seen e n (e n) → e n ≤ y) ∧ (y < e n ∨ maximum ≤ y) := by
  constructor
  · intro h
    refine ⟨fun i j hij hj => h i j hij (by omega), ?_, ?_⟩
    · rintro ⟨i, hi, he⟩
      simpa only [he] using (h i n hi (by omega)).1 he
    · obtain ⟨i, hi, he⟩ := present
      by_cases smaller : y < e n
      · exact .inl smaller
      · right
        by_cases greater : maximum ≤ y
        · exact greater
        · have hdrop : e n < e i := by omega
          have restriction := (h i n hi (by omega)).2 hdrop
          omega
  · rintro ⟨h, hequal, hdrop⟩ i j hij hj
    by_cases last : j = n
    · subst j
      have hi := greatest (e i) ⟨i, hij, rfl⟩
      refine ⟨fun he => he ▸ hequal ⟨i, hij, he⟩, fun _ => ?_⟩
      omega
    · exact h i j hij (by omega)

def originalRightBad (a b c : ℕ) : Prop :=
  (b < a ∧ b = c) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a)

theorem originalRightBad_iff (a b c : ℕ) :
    originalRightBad a b c ↔ a ≠ b ∧ c < a ∧ c ≤ b := by
  unfold originalRightBad
  omega

def OriginalRightAdmissible (e : ℕ → ℕ) (n y : ℕ) : Prop :=
  ∀ i j, i < j → j < n → ¬ originalRightBad (e i) (e j) y

theorem originalRight_succ_iff (e : ℕ → ℕ) (n : ℕ) :
    Avoids originalRightBad e (n + 1) ↔
      Avoids originalRightBad e n ∧ OriginalRightAdmissible e n (e n) := by
  constructor
  · intro h
    exact ⟨fun i j k hij hjk hk => h i j k hij hjk (by omega),
      fun i j hij hj => h i j n hij hj (by omega)⟩
  · rintro ⟨avoids, admissible⟩ i j k hij hjk hkn
    by_cases last : k = n
    · subst k
      exact admissible i j hij hjk
    · exact avoids i j k hij hjk (by omega)

private theorem originalRight_seen_le (e : ℕ → ℕ) (n maximum y a : ℕ)
    (present : Seen e n maximum) (seen : Seen e n a) (smaller : a < maximum)
    (legal : OriginalRightAdmissible e n y) : a ≤ y := by
  obtain ⟨i, hi, hiValue⟩ := present
  obtain ⟨j, hj, hjValue⟩ := seen
  by_cases bound : a ≤ y
  · exact bound
  · exfalso
    by_cases order : i < j
    · exact legal i j order hj ((originalRightBad_iff _ _ _).2 (by omega))
    · have different : i ≠ j := by
        intro eq
        subst j
        omega
      exact legal j i (by omega) hi ((originalRightBad_iff _ _ _).2 (by omega))

/-- Appending below the maximum raises the legal threshold strictly above
the appended value. A new maximum raises it to the old maximum. An
additional copy of the maximum leaves the threshold in place. -/
theorem originalRight_admissible_succ (e : ℕ → ℕ) (n maximum y : ℕ)
    (present : Seen e n maximum) (greatest : ∀ a, Seen e n a → a ≤ maximum) :
    OriginalRightAdmissible e (n + 1) y ↔
      OriginalRightAdmissible e n y ∧
        (e n < maximum → e n < y) ∧ (maximum < e n → maximum ≤ y) := by
  constructor
  · intro h
    obtain ⟨i, hi, ei⟩ := present
    refine ⟨fun i j hij hj => h i j hij (by omega), ?_, ?_⟩
    · intro smaller
      by_cases bound : e n < y
      · exact bound
      · exact False.elim (h i n hi (by omega) ((originalRightBad_iff _ _ _).2 (by omega)))
    · intro greater
      by_cases bound : maximum ≤ y
      · exact bound
      · exact False.elim (h i n hi (by omega) ((originalRightBad_iff _ _ _).2 (by omega)))
  · rintro ⟨old, lower, higher⟩ i j hij hj bad
    by_cases last : j = n
    · subst j
      obtain ⟨different, less, le⟩ := (originalRightBad_iff _ _ _).1 bad
      have hmax := greatest (e i) ⟨i, hij, rfl⟩
      rcases Nat.lt_trichotomy (e n) maximum with lt | eq | gt
      · have := lower lt
        omega
      · have below : e i < maximum := by omega
        have := originalRight_seen_le _ _ _ _ _ present ⟨i, hij, rfl⟩ below old
        omega
      · have := higher gt
        omega
    · exact old i j hij (by omega) bad

end Class129
