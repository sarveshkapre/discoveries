import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic

/-!
# Permuted continued fractions and a one-term shift

A105787 appends the maximum numerator, A110497 the maximum denominator.
First show that every maximizing denominator discards a minimum entry.
Then apply this to the extra initial 1 in the denominator history.
-/

open List

namespace ContinuedMax

def Positive (xs : List ℕ) : Prop := ∀ x ∈ xs, 0 < x

lemma positive_cons {x : ℕ} {xs : List ℕ} :
    Positive (x :: xs) ↔ 0 < x ∧ Positive xs := by
  simp [Positive]

lemma Positive.perm {xs ys : List ℕ} (h : Positive xs) (p : xs ~ ys) : Positive ys :=
  fun a ha => h a (p.mem_iff.mpr ha)

/-- The continuant pair (P, Q). The empty tail represents a formal (1, 0). -/
def pair : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | x :: xs => (x * (pair xs).1 + (pair xs).2, (pair xs).1)

def P (xs : List ℕ) : ℕ := (pair xs).1

def Q (xs : List ℕ) : ℕ := (pair xs).2

lemma P_cons (x : ℕ) (xs : List ℕ) : P (x :: xs) = x * P xs + Q xs := rfl

lemma Q_cons (x : ℕ) (xs : List ℕ) : Q (x :: xs) = P xs := rfl

lemma pos {xs : List ℕ} (h : Positive xs) : 0 < P xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := positive_cons.mp h
    rw [P_cons]
    exact Nat.add_pos_left (Nat.mul_pos hx (ih hxs)) _

lemma reduced (xs : List ℕ) : Nat.Coprime (P xs) (Q xs) := by
  induction xs with
  | nil => exact Nat.coprime_one_left 0
  | cons x xs ih =>
    rw [P_cons, Q_cons, add_comm, Nat.coprime_add_mul_right_left]
    exact ih.symm

/-- A literal rational evaluation, with the empty tail contributing zero. -/
def cf : List ℕ → ℚ
  | [] => 0
  | x :: xs => x + (cf xs)⁻¹

lemma eval_eq {xs : List ℕ} (h : Positive xs) :
    cf xs = (P xs : ℚ) / Q xs := by
  induction xs with
  | nil => simp [cf, P, Q, pair]
  | cons x xs ih =>
    have hs := (positive_cons.mp h).2
    have hp : (P xs : ℚ) ≠ 0 := by exact_mod_cast (pos hs).ne'
    rw [cf, ih hs, inv_div, P_cons, Q_cons, Nat.cast_add, Nat.cast_mul]
    field_simp

/-- Both optimization scores are the actual numerator and denominator in lowest terms. -/
theorem scores {x : ℕ} {xs : List ℕ} (h : Positive (x :: xs)) :
    (cf (x :: xs)).num = P (x :: xs) ∧ (cf (x :: xs)).den = Q (x :: xs) := by
  have hq : (0 : ℤ) < Q (x :: xs) := by
    rw [Q_cons]
    exact_mod_cast pos (positive_cons.mp h).2
  have hc : (P (x :: xs) : ℤ).natAbs.Coprime (Q (x :: xs) : ℤ).natAbs := by
    simpa using reduced (x :: xs)
  rw [eval_eq h]
  constructor
  · simpa using Rat.num_div_eq_of_coprime hq hc
  · apply Int.ofNat_inj.mp
    simpa using Rat.den_div_eq_of_coprime hq hc

lemma replace_digit {a b : ℕ} (h : a < b) (l r : List ℕ)
    (hp : Positive (l ++ a :: r)) :
    P (l ++ a :: r) < P (l ++ b :: r) ∧ Q (l ++ a :: r) ≤ Q (l ++ b :: r) := by
  induction l with
  | nil =>
    rw [nil_append, nil_append, P_cons, P_cons, Q_cons, Q_cons]
    exact ⟨Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h
      (pos (positive_cons.mp hp).2)) _, le_rfl⟩
  | cons x l ih =>
    obtain ⟨hx, hp⟩ := positive_cons.mp hp
    obtain ⟨h₁, h₂⟩ := ih hp
    simp only [cons_append, P_cons, Q_cons]
    exact ⟨Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₁ hx) h₂, h₁.le⟩

/-- Maximum over permutations, retaining all multiplicities of entries in the list. -/
def best (score : List ℕ → ℕ) (xs : List ℕ) : ℕ :=
  xs.permutations.toFinset.sup score

lemma below {xs ys : List ℕ} (p : ys ~ xs) (s : List ℕ → ℕ) : s ys ≤ best s xs := by
  exact Finset.le_sup (f := s) (mem_toFinset.mpr (mem_permutations.mpr p))

lemma attained (xs : List ℕ) (s : List ℕ → ℕ) :
    ∃ ys, ys ~ xs ∧ s ys = best s xs := by
  have hn : xs.permutations.toFinset.Nonempty :=
    ⟨xs, mem_toFinset.mpr (mem_permutations.mpr (Perm.refl xs))⟩
  obtain ⟨ys, hy, h⟩ := Finset.exists_max_image _ s hn
  have p := mem_permutations.mp (mem_toFinset.mp hy)
  exact ⟨ys, p, le_antisymm (below p s) (Finset.sup_le h)⟩

/-- If b is put first instead of the least entry a, move a to the front and
replace a by b in the tail. This strictly increases the denominator. -/
lemma wrong_head {a b : ℕ} {xs ys : List ℕ} (hp : Positive (a :: xs))
    (hab : a < b) (p : (b :: ys) ~ (a :: xs)) : Q (b :: ys) < best P xs := by
  have ha : a ∈ b :: ys := p.mem_iff.mpr (mem_cons_self ..)
  obtain ⟨l, r, rfl⟩ := mem_iff_append.mp ((mem_cons.mp ha).resolve_left hab.ne)
  have hs := (positive_cons.mp (hp.perm p.symm)).2
  have ht : (a :: (l ++ b :: r)) ~ (b :: (l ++ a :: r)) :=
    (perm_middle.cons a).trans
      ((Perm.swap b a (l ++ r)).trans (perm_middle.symm.cons b))
  exact (replace_digit hab l r hs).1.trans_le (below (ht.trans p).cons_inv P)

/-- Removing a minimum entry converts the denominator maximum to a numerator maximum. -/
theorem discard {a : ℕ} {xs : List ℕ} (hp : Positive (a :: xs))
    (hl : ∀ x ∈ xs, a ≤ x) : best Q (a :: xs) = best P xs := by
  apply le_antisymm
  · obtain ⟨_ | ⟨b, ys⟩, p, e⟩ := attained (a :: xs) Q
    · exact (List.not_perm_nil_cons _ _ p).elim
    rw [← e]
    have ha : a ≤ b := by
      rcases mem_cons.mp (p.mem_iff.mp (mem_cons_self ..)) with h | h
      · exact h.ge
      · exact hl b h
    rcases ha.eq_or_lt with rfl | h
    · exact below p.cons_inv P
    · exact (wrong_head hp h p).le
  · obtain ⟨ys, p, e⟩ := attained xs P
    rw [← e]
    exact below (p.cons a) Q

/-- Characterization of every maximizing arrangement, including tied minima. -/
theorem maximizer {a b : ℕ} {xs ys : List ℕ} (hp : Positive (a :: xs))
    (hl : ∀ x ∈ xs, a ≤ x) (p : (b :: ys) ~ (a :: xs)) :
    Q (b :: ys) = best Q (a :: xs) ↔ b = a ∧ P ys = best P xs := by
  rw [discard hp hl]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  rcases mem_cons.mp (p.mem_iff.mp (mem_cons_self ..)) with e | e
  · exact e
  exact ((hl b e).eq_or_lt.resolve_right (fun hlt => (wrong_head hp hlt p).ne h)).symm

/-- Generate a list in chronological order. The initial score is 1 by convention. -/
def history (s : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | i + 2 => history s (i + 1) ++ [best s (history s (i + 1))]

/-- The value at OEIS index i + 1. -/
def term (s : List ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => best s (history s (i + 1))

lemma history_succ (s : List ℕ → ℕ) (i : ℕ) :
    history s (i + 1) = history s i ++ [term s i] := by
  cases i <;> rfl

lemma numer_term (i : ℕ) : term P i = best P (history P i) := by
  cases i with
  | zero =>
    obtain ⟨ys, h, he⟩ := attained (history P 0) P
    have hy : ys = [] := (List.Perm.nil_eq h.symm).symm
    rw [← he, hy]
    rfl
  | succ i => rfl

lemma numer_pos (i : ℕ) : Positive (history P i) := by
  induction i with
  | zero => simp [history, Positive]
  | succ i ih =>
    rw [history_succ]
    have h : 0 < term P i := by
      rw [numer_term]
      exact (pos ih).trans_le (below (Perm.refl _) P)
    intro x hx
    rcases mem_append.mp hx with hmem | hmem
    · exact ih x hmem
    · rwa [mem_singleton.mp hmem]

theorem history_shift (i : ℕ) : history Q (i + 1) = 1 :: history P i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history_succ Q, term, ih, history_succ P, numer_term]
    have hp := numer_pos i
    rw [discard (positive_cons.mpr ⟨by decide, hp⟩) hp]
    rfl

/-- Fischer's shift. Denominator index i + 2 equals numerator index i + 1. -/
theorem formula (i : ℕ) : term Q (i + 1) = term P i := by
  have hp := numer_pos i
  rw [term, history_shift, discard (positive_cons.mpr ⟨by decide, hp⟩) hp, numer_term]

end ContinuedMax
