import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# All decimal subsequence multiples (A185867)

A single-digit multiplier can add just one digit. Writing the number
around that insertion gives a small arithmetic certificate for every
term that does not end in zero. Removing trailing zeros is reversible.
-/

namespace DecimalInsertion

variable {m k p : ℕ} {s t : List ℕ}

/-- Read most significant digit first, with no leading zero. -/
def Good (m : ℕ) : Prop := 0 < m ∧
  ∃ k, 1 < k ∧ k < 10 ∧
    (Nat.digits 10 m).reverse.Sublist (Nat.digits 10 (k * m)).reverse

private lemma insertion (h : s.Sublist t) (e : t.length = s.length + 1) :
    ∃ u v : List ℕ, ∃ d : ℕ, s = u ++ v ∧ t = u ++ d :: v := by
  induction h with
  | slnil => simp at e
  | @cons s t d h =>
    have eq := h.eq_of_length (by simp at e; omega)
    exact ⟨[], t, d, eq, rfl⟩
  | @cons_cons s t d h ih =>
    obtain ⟨u, v, x, a, b⟩ := ih (by simp at e; omega)
    exact ⟨d :: u, v, x, by simp [a], by simp [b]⟩

/-- The sublist condition can be realized by removing exactly one digit. -/
theorem split_digits (hm : 0 < m) (hk : 1 < k) (hu : k < 10)
    (h : (Nat.digits 10 m).Sublist (Nat.digits 10 (k * m))) :
    ∃ a c d p : ℕ, c < 10 ^ p ∧ d < 10 ∧
      m = c + 10 ^ p * a ∧ k * m = c + 10 ^ p * (d + 10 * a) := by
  have lt : m < 10 ^ (Nat.digits 10 m).length :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) m).mp le_rfl
  have bound : (Nat.digits 10 (k * m)).length ≤ (Nat.digits 10 m).length + 1 := by
    rw [Nat.digits_length_le_iff (by decide), pow_succ']
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hu.le) (Nat.mul_lt_mul_of_pos_left lt (by decide))
  have small : (Nat.digits 10 m).length < (Nat.digits 10 (k * m)).length := by
    by_contra! he
    have e := congrArg (Nat.ofDigits 10) (h.eq_of_length_le he)
    rw [Nat.ofDigits_digits, Nat.ofDigits_digits] at e
    exact (lt_mul_of_one_lt_left hm hk).ne e
  obtain ⟨u, v, d, a, b⟩ := insertion h (by omega)
  refine ⟨Nat.ofDigits 10 v, Nat.ofDigits 10 u, d, u.length, ?_, ?_, ?_, ?_⟩
  · apply Nat.ofDigits_lt_base_pow_length (by decide)
    exact fun x hx => Nat.digits_lt_base (m := m) (by decide) (by rw [a]; simp [hx])
  · exact Nat.digits_lt_base (m := k * m) (by decide) (by rw [b]; simp)
  · have eq := Nat.ofDigits_digits 10 m
    rw [a, Nat.ofDigits_append] at eq
    exact eq.symm
  · have eq := Nat.ofDigits_digits 10 (k * m)
    rw [b, Nat.ofDigits_append, Nat.ofDigits_cons] at eq
    exact eq.symm

theorem trailing_zero (m : ℕ) : Good (10 * m) ↔ Good m := by
  by_cases hm : m = 0
  · simp [hm]
  have hp : 0 < m := by omega
  have e (k : ℕ) (hk : 1 < k) :
      (Nat.digits 10 (10 * m)).Sublist (Nat.digits 10 (k * (10 * m))) ↔
      (Nat.digits 10 m).Sublist (Nat.digits 10 (k * m)) := by
    rw [mul_left_comm k 10 m, Nat.digits_base_mul (by decide) hp,
      Nat.digits_base_mul (by decide) (Nat.mul_pos (by omega) hp), List.cons_sublist_cons]
  simp only [Good, List.reverse_sublist]
  exact ⟨fun ⟨_, k, l, u, g⟩ => ⟨hp, k, l, u, (e k l).mp g⟩,
    fun ⟨_, k, l, u, g⟩ => ⟨by omega, k, l, u, (e k l).mpr g⟩⟩

def seeds : List ℕ :=
  [2, 4, 5, 6, 8, 15, 18, 25, 35, 45, 75, 125, 175, 225, 275, 375,
    475, 575, 625, 675, 875, 1125, 1375, 1625, 1875, 2375, 2625, 2875,
    3375, 3625, 3875, 4625, 4875, 5625, 5875, 6875, 7875]

/-- If there are four or more digits below the insertion, the factor k−1
cannot absorb enough powers of ten to leave m nonzero modulo ten. -/
private lemma short_suffix (hn : ¬10 ∣ m) (hk : 1 < k) (hu : k < 10)
    (he : 10 ^ p ∣ (k - 1) * m) : p < 4 := by
  by_contra! h
  have e : 10000 ∣ (k - 1) * m := dvd_trans (Nat.pow_dvd_pow 10 h) he
  interval_cases k <;> norm_num at e <;> omega

private lemma certificate :
    ∀ k ∈ List.range 10, 1 < k →
    ∀ p ∈ List.range 4,
    ∀ a ∈ List.range 8,
    ∀ r ∈ List.range 8, r < k - 1 → (10 - k) * a ≤ r →
    k - 1 ∣ 10 ^ p * r →
    let u := 10 ^ p * r / (k - 1) + 10 ^ p * a
    ¬10 ∣ u → u ∈ seeds := by
  decide +kernel

private lemma witnesses :
    ∀ m ∈ seeds, 0 < m ∧ ¬10 ∣ m ∧ m ≤ 7875 ∧
      ∃ k : ℕ, k < 10 ∧ 1 < k ∧ (Nat.digits 10 m).Sublist (Nat.digits 10 (k * m)) := by
  decide +kernel

theorem core (h : Good m) (hn : ¬10 ∣ m) : m ∈ seeds := by
  obtain ⟨hm, k, hk, hu, hd⟩ := h
  obtain ⟨a, c, d, p, hc, _, em, ek⟩ := split_digits hm hk hu (List.reverse_sublist.mp hd)
  have div : 10 ^ p ∣ (k - 1) * m := by
    refine ⟨9 * a + d, ?_⟩
    have e : (k - 1) * m + m = k * m := by rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
    apply Nat.add_right_cancel (m := m)
    rw [e, ek, em]
    ring
  have hp := short_suffix hn hk hu div
  let r := (10 - k) * a + d
  have eq : (k - 1) * c = 10 ^ p * r := by
    rw [em] at ek
    have row : (k - 1) * c + c = k * c := by
      rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
    have s : k * (10 ^ p * a) + 10 ^ p * ((10 - k) * a) = 10 ^ p * (10 * a) := by
      calc
        _ = 10 ^ p * ((k + (10 - k)) * a) := by ring
        _ = _ := by rw [Nat.add_sub_of_le hu.le]
    unfold r
    linarith
  have hr : r < k - 1 := by
    have he : 10 ^ p * r < 10 ^ p * (k - 1) := by
      rw [← eq, mul_comm (10 ^ p)]
      exact Nat.mul_lt_mul_of_pos_left hc (by omega)
    exact Nat.lt_of_mul_lt_mul_left he
  have hlow : (10 - k) * a ≤ r := Nat.le_add_right _ _
  have ha : a < 8 := by
    have := Nat.le_mul_of_pos_left a (show 0 < 10 - k by omega)
    omega
  have hc' : 10 ^ p * r / (k - 1) = c := by
    rw [← eq, Nat.mul_div_cancel_left _ (by omega)]
  have he := certificate k (List.mem_range.mpr hu) hk p (List.mem_range.mpr hp)
    a (List.mem_range.mpr ha) r (List.mem_range.mpr (by omega)) hr hlow ⟨c, eq.symm⟩
  rw [hc', ← em] at he
  exact he hn

theorem seed_iff (m : ℕ) : m ∈ seeds ↔ Good m ∧ ¬10 ∣ m := by
  constructor
  · intro h
    obtain ⟨hp, hn, _, k, hu, hk, he⟩ := witnesses m h
    exact ⟨⟨hp, k, hk, hu, List.reverse_sublist.mpr he⟩, hn⟩
  · exact fun h => core h.1 h.2

theorem classify (m : ℕ) : Good m ↔ ∃ s ∈ seeds, ∃ p : ℕ, m = 10 ^ p * s := by
  constructor
  · intro h
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases e : 10 ∣ m
      · obtain ⟨r, rfl⟩ := e
        have hp := h.1
        obtain ⟨s, hs, p, he⟩ := ih r (by omega) ((trailing_zero _).mp h)
        exact ⟨s, hs, p + 1, by rw [he, pow_succ', mul_assoc]⟩
      · exact ⟨m, core h e, 0, by simp⟩
  · rintro ⟨s, hs, p, rfl⟩
    induction p with
    | zero => simpa using ((seed_iff s).mp hs).1
    | succ p ih => rw [pow_succ', mul_assoc, trailing_zero]; exact ih

theorem last : IsGreatest {m : ℕ | Good m ∧ ¬10 ∣ m} 7875 := by
  refine ⟨(seed_iff 7875).mp (by decide), ?_⟩
  intro m hm
  exact (witnesses m ((seed_iff m).mpr hm)).2.2.1

theorem exceptional_count : seeds.Nodup ∧ seeds.length = 37 := by decide

private def early :=
  ((List.range 4).flatMap fun p => seeds.map fun s => 10 ^ p * s).filter (· ≤ 7875)

theorem position :
    ∃ s : Finset ℕ, s.card = 72 ∧ ∀ m, m ∈ s ↔ Good m ∧ m ≤ 7875 := by
  refine ⟨early.toFinset, by decide +kernel, ?_⟩
  intro m
  simp only [List.mem_toFinset, early, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.mem_range, decide_eq_true_eq, classify]
  constructor
  · rintro ⟨⟨p, _, s, hs, he⟩, hl⟩
    exact ⟨⟨s, hs, p, he.symm⟩, hl⟩
  · rintro ⟨⟨s, hs, p, rfl⟩, hl⟩
    have h : p < 4 := by
      have l := Nat.le_mul_of_pos_right (10 ^ p) (witnesses s hs).1
      by_contra! e
      have : 10000 ≤ 10 ^ p := Nat.pow_le_pow_right (by decide : 0 < 10) e
      omega
    exact ⟨⟨p, h, s, hs, rfl⟩, hl⟩

end DecimalInsertion
