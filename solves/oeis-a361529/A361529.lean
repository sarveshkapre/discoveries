import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Periods for noncrossing partitions with distinct block sizes

Peter Kildeager's A361529. We use the classical fixed-profile formula
of Kreweras as the counting representation. Profiles are lists of
strictly increasing positive sizes, with no zero parts.
-/

open Finset

namespace DistinctBlocks

variable {n k m t : ℕ} {l : List ℕ}

private def shift (l : List ℕ) := l.map Nat.succ

private def front (l : List ℕ) := 1 :: shift l

def profiles : ℕ → ℕ → Finset (List ℕ)
  | n, 0 => if n = 0 then {[]} else ∅
  | n, k + 1 =>
    if _h : k + 1 ≤ n then
      (profiles (n - (k + 1)) (k + 1)).image shift ∪
      (profiles (n - (k + 1)) k).image front
    else ∅
termination_by n _ => n
decreasing_by all_goals omega

def Profile (l : List ℕ) (n k : ℕ) : Prop :=
  l.length = k ∧ l.sum = n ∧ (0 :: l).Pairwise (· < ·)

private theorem shift_sum (l : List ℕ) : (shift l).sum = l.sum + l.length := by
  induction l with
  | nil => simp [shift]
  | cons a l ih =>
    simp only [shift, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem shift_single (l : List ℕ) :
    (0 :: shift l).Pairwise (· < ·) ↔ l.Pairwise (· < ·) := by
  simp [shift, List.pairwise_map]

private theorem front_single (l : List ℕ) :
    (0 :: front l).Pairwise (· < ·) ↔ (0 :: l).Pairwise (· < ·) := by
  simp [front, shift, List.pairwise_map]

private theorem split_profile (h : Profile l n (k + 1)) :
    k + 1 ≤ n ∧ ((∃ q, Profile q (n - (k + 1)) (k + 1) ∧ shift q = l) ∨
      ∃ q, Profile q (n - (k + 1)) k ∧ front q = l) := by
  obtain ⟨hl, hs, ho⟩ := h
  have eq : shift (l.map Nat.pred) = l := by
    unfold shift
    rw [List.map_map, List.map_congr_left (g := id)]
    · simp
    · intro x hx
      exact Nat.succ_pred_eq_of_pos (List.pairwise_cons.mp ho |>.1 x hx)
  generalize hq : l.map Nat.pred = q at eq
  subst l
  have ord := (shift_single q).mp ho
  rw [shift_sum] at hs
  simp only [shift, List.length_map] at hl
  refine ⟨by omega, ?_⟩
  cases q with
  | nil => simp at hl
  | cons x q =>
    cases x with
    | zero =>
      right
      rw [List.length_cons] at hl
      rw [List.sum_cons, List.length_cons] at hs
      exact ⟨q, ⟨by omega, by omega, ord⟩, rfl⟩
    | succ x =>
      have hx : ∀ a ∈ x.succ :: q, 0 < a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · omega
        · exact (Nat.succ_pos _).trans ((List.pairwise_cons.mp ord).1 a ha)
      exact .inl ⟨_, ⟨hl, by omega, List.pairwise_cons.mpr ⟨hx, ord⟩⟩, rfl⟩

theorem mem_profiles : l ∈ profiles n k ↔ Profile l n k := by
  induction n using Nat.strong_induction_on generalizing k l with
  | h n ih =>
    cases k with
    | zero =>
      rw [profiles]
      by_cases e : n = 0
      · subst n; simp [Profile]; aesop
      · simp [e, Profile]; aesop
    | succ k =>
      rw [profiles]
      by_cases e : k + 1 ≤ n
      · rw [dif_pos e]
        simp only [mem_union, mem_image, ih (n - (k + 1)) (by omega)]
        constructor
        · rintro (⟨q, ⟨hl, hs, ho⟩, rfl⟩|⟨q, ⟨hl, hs, ho⟩, rfl⟩)
          · exact ⟨by simp [shift, hl], by rw [shift_sum]; omega,
              (shift_single q).mpr (List.pairwise_cons.mp ho).2⟩
          · exact ⟨by simp [front, shift, hl], by rw [front, List.sum_cons, shift_sum]; omega,
              (front_single q).mpr ho⟩
        · exact fun h => (split_profile h).2
      · rw [dif_neg e]
        exact iff_of_false (notMem_empty _) (fun h => e (split_profile h).1)

/-- Number of possible sets of k distinct positive block sizes adding up to n. -/
def D (n k : ℕ) := (profiles n k).card

private theorem drop (n k : ℕ) : D (n + (k + 1)) (k + 1) = D n (k + 1) + D n k := by
  have disj : Disjoint ((profiles n (k + 1)).image shift) ((profiles n k).image front) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    obtain ⟨s, _, he⟩ := mem_image.mp hy
    have h : 1 ∈ shift q := by rw [← he]; exact List.mem_cons_self
    obtain ⟨a, ha, ha'⟩ := List.mem_map.mp h
    have := (List.pairwise_cons.mp (mem_profiles.mp hq).2.2).1 a ha
    omega
  have inj : Function.Injective shift := Nat.succ_injective.list_map
  have inj' : Function.Injective front := fun _ _ h => inj (List.cons.inj h).2
  unfold D
  rw [profiles, dif_pos (by omega), Nat.add_sub_cancel, card_union_of_disjoint disj,
    card_image_of_injective _ inj, card_image_of_injective _ inj']

private theorem one_size (n : ℕ) (hn : 1 ≤ n) : D n 1 = 1 := by
  have he : profiles n 1 = {[n]} := by
    ext l
    rw [mem_profiles, mem_singleton]
    constructor
    · rintro ⟨hl, hs, _⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
      simp at hs
      rw [hs]
    · rintro rfl
      simp [Profile]; omega
  rw [D, he, card_singleton]

private theorem two_step (hn : 1 ≤ n) : D (n + 2) 2 = D n 2 + 1 := by
  rw [drop n 1, one_size n hn]

private theorem three_step (n : ℕ) : D (n + 3) 3 = D n 3 + D n 2 := drop n 2

private theorem two_four (hn : 1 ≤ n) : D (n + 4) 2 ≡ D n 2 [MOD 2] := by
  rw [two_step (n := n + 2) (by omega), two_step hn]
  unfold Nat.ModEq; omega

private theorem two_six (hn : 1 ≤ n) : D (n + 6) 2 ≡ D n 2 [MOD 3] := by
  rw [two_step (n := n + 4) (by omega), two_step (n := n + 2) (by omega), two_step hn]
  unfold Nat.ModEq; omega

private theorem two_eighteen (hn : 1 ≤ n) : D (n + 18) 2 ≡ D n 2 [MOD 3] :=
  (two_six (n := n + 12) (by omega)).trans
    ((two_six (n := n + 6) (by omega)).trans (two_six hn))

/-- The six-step increment in the three-part count repeats modulo three. -/
private theorem three_eighteen (hn : 1 ≤ n) : D (n + 18) 3 ≡ D n 3 [MOD 3] := by
  have e₀ := two_six hn
  have e₁ := two_six (n := n + 3) (by omega)
  have e₂ := two_six (n := n + 6) (by omega)
  have e₃ := two_six (n := n + 9) (by omega)
  rw [three_step (n + 15), three_step (n + 12), three_step (n + 9), three_step (n + 6),
    three_step (n + 3), three_step n]
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.ModEq] at *
  omega

/-- Kreweras's enumeration specialized to distinct sizes. The leading one
is the single block for positive n and the empty partition for n = 0.
The extra end terms are zero since a profile cannot have more than n parts. -/
def a (n : ℕ) : ℕ :=
  1 + ∑ i ∈ range (n + 2), n.descFactorial (i + 1) * D n (i + 2)

private theorem truncate (n t : ℕ) (h : 2 ≤ t) :
    1 + ∑ i ∈ range t, n.descFactorial (i + 1) * D n (i + 2) ≡
      1 + n * D n 2 + (n - 1) * n * D n 3 [MOD 6] := by
  induction t, h using Nat.le_induction with
  | base =>
    simp [sum_range_succ, Nat.descFactorial_succ, add_assoc, Nat.ModEq]
  | succ t ht ih =>
    have hd : 6 ∣ n.descFactorial (t + 1) :=
      (Nat.factorial_dvd_factorial (show 3 ≤ t + 1 by omega)).trans
        (Nat.factorial_dvd_descFactorial n _)
    rw [sum_range_succ, ← add_assoc]
    simpa using ih.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd (D n (t + 2))))

private theorem reduce₂ (n : ℕ) : a n ≡ 1 + n * D n 2 [MOD 2] := by
  have h := Nat.ModEq.of_dvd (by decide : 2 ∣ 6) (truncate n (n + 2) (by omega))
  have he : 2 ∣ (n - 1) * n := by
    simpa [Nat.descFactorial_succ] using Nat.factorial_dvd_descFactorial n 2
  have h₀ := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left he (D n 3))
  exact h.trans (by simpa using h₀.add_left (1 + n * D n 2))

private theorem reduce₃ (n : ℕ) : a n ≡ 1 + n * D n 2 + (n - 1) * n * D n 3 [MOD 3] :=
  Nat.ModEq.of_dvd (by decide : 3 ∣ 6) (truncate n (n + 2) (by omega))

def Period (m t : ℕ) := ∀ n, a (n + t) ≡ a n [MOD m]

theorem mod_two : Period 2 4 := by
  intro n
  refine (reduce₂ _).trans (Nat.ModEq.trans ?_ (reduce₂ _).symm)
  have e : n + 4 ≡ n [MOD 2] := by unfold Nat.ModEq; omega
  cases n with
  | zero =>
    simpa using (e.mul_right (D 4 2)).add_left 1
  | succ n => exact (e.mul (two_four (by omega))).add_left 1

theorem mod_three : Period 3 18 := by
  intro n
  refine (reduce₃ _).trans (Nat.ModEq.trans ?_ (reduce₃ _).symm)
  have e : n + 18 ≡ n [MOD 3] := by unfold Nat.ModEq; omega
  cases n with
  | zero =>
    simpa using ((e.mul_right (D 18 2)).add_left 1).add
      ((e.mul_left 17).mul_right (D 18 3))
  | succ n =>
    have e' : n.succ + 18 - 1 ≡ n.succ - 1 [MOD 3] := by unfold Nat.ModEq; omega
    exact ((e.mul (two_eighteen (by omega))).add_left 1).add
      ((e'.mul e).mul (three_eighteen (by omega)))

/-! A small recurrence for the finite comparisons in the minimal-period proof. -/

private def d₂ (n : ℕ) := (n - 1) / 2

private def d₃ : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | n + 3 => d₃ n + d₂ n

private theorem no_profile (h : n < k) : D n k = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [D, profiles, dif_neg (by omega), card_empty]

private theorem two_eq (n : ℕ) : D n 2 = d₂ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact no_profile (by decide : 0 < 2)
    | 1 => exact no_profile (by decide : 1 < 2)
    | 2 =>
      rw [show 2 = 0 + 2 from rfl, drop 0 1, no_profile (by decide : 0 < 2),
        no_profile (by decide : 0 < 1)]
      rfl
    | n + 3 =>
      rw [two_step (n := n + 1) (by omega), ih (n + 1) (by omega)]
      unfold d₂
      omega

private theorem three_eq (n : ℕ) : D n 3 = d₃ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact no_profile (by decide : 0 < 3)
    | 1 => exact no_profile (by decide : 1 < 3)
    | 2 => exact no_profile (by decide : 2 < 3)
    | n + 3 => rw [three_step, ih n (by omega), two_eq, d₃]

private def residue (n : ℕ) := 1 + n * d₂ n + (n - 1) * n * d₃ n

private theorem test (hm : m ∣ 6) (h : Period m t) (n : ℕ) :
    residue (n + t) % m = residue n % m := by
  have red (j : ℕ) : a j ≡ residue j [MOD m] := by
    unfold residue
    rw [← three_eq, ← two_eq]
    exact Nat.ModEq.of_dvd hm (truncate j (j + 2) (by omega))
  exact (red _).symm.trans ((h n).trans (red _))

def LeastPeriod (m t : ℕ) := 0 < t ∧ Period m t ∧ ∀ u, 0 < u → Period m u → t ≤ u

theorem least_two : LeastPeriod 2 4 := by
  refine ⟨by decide, mod_two, ?_⟩
  intro t ht h
  have certificate : ∀ i : Fin 4, residue (3 + i.val) % 2 = residue 3 % 2 → i.val = 0 := by
    decide
  by_contra! lt
  exact ht.ne' (certificate ⟨t, lt⟩ (test (by decide) h 3))

theorem least_three : LeastPeriod 3 18 := by
  refine ⟨by decide, mod_three, ?_⟩
  intro t ht h
  have certificate : ∀ i : Fin 18, residue (11 + i.val) % 3 = residue 11 % 3 →
      residue (14 + i.val) % 3 = residue 14 % 3 → i.val = 0 := by
    decide
  by_contra! lt
  exact ht.ne' (certificate ⟨t, lt⟩ (test (by decide) h 11) (test (by decide) h 14))

end DistinctBlocks
