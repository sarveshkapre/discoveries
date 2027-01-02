import Arithmetic
import OMAStatements.S_oeis_a218976_c2

/-!
# Minimality in the increasing version of OEIS A218976

Every choice except 242 comes with a concrete factorial argument. At 242
the previous denominator already rules out any smaller admissible choice.
All results in this file use only kernel computation and the standard axioms.
-/

namespace StrictFactorial
open OMA.S_oeis_a218976_c2

theorem admissible (valid : ∀ n, 10 ≤ n → Good n) : Admissible choices := by
  intro k hk
  apply dvd_of_le4
  have h := valid (k+9) (by omega)
  unfold Good at h
  rw [Nat.add_sub_cancel, ← floorSum_eq] at h
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/774e403dca8351c9e2a857e7a828f9081b70b9e5/proofs/oeis-a218976.lean
-- Adapted from ryamauchi, Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
theorem take_sum_le (m k : ℕ) :
    ((choices.take m).map (fun d => k / d)).sum ≤ (choices.map (fun d => k / d)).sum := by
  rw [List.map_take]
  have := List.sum_take_add_sum_drop (choices.map (fun d => k / d)) m
  omega

theorem prefix_valid (valid : Admissible choices) (m : ℕ) : Admissible (choices.take m) := by
  intro k hk
  exact (pow_dvd_pow 10 (by have := take_sum_le m k; omega)).trans (valid k hk)

theorem take_step : ∀ m, m < 58 →
    choices.take (m+1) = choices.take m ++ [choices.getD m 0] := by
  decide +kernel

theorem increasing : ∀ m, m < 58 → 0 < choices.getD m 0 ∧
    ∀ y ∈ choices.take m, y < choices.getD m 0 := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/774e403dca8351c9e2a857e7a828f9081b70b9e5/proofs/oeis-a218976.lean
-- Adapted from ryamauchi, Apache-2.0. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
def dsf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 5 + dsf f (n / 5)

theorem dsf_eq : ∀ f n, n < 5 ^ f → dsf f n = ds n := by
  intro f
  induction f with
  | zero =>
    intro n h
    have h0 : n = 0 := by simpa using h
    rw [h0, ds_zero]; rfl
  | succ f ih =>
    intro n h
    have h1 : n / 5 < 5 ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact h
    rw [ds_step n, ← ih _ h1]
    rfl

/-- Row 5 uses strict increase instead of a factorial argument. -/
def witnesses : List ℕ := [
  5, 15, 115, 240, 0,
  490, 990, 2490, 9990, 14965,
  31110, 62490, 78115, 249990, 249990,
  264865, 1093680, 1109365, 2265490, 4999860,
  4999990, 5837040, 24999990, 25249860, 26011860,
  36249090, 80070865, 190999990, 242090610, 730077240,
  976562240, 1210466865, 3661245600, 5126859360, 10986168740,
  10986249240, 17040234240, 36365078065, 121579901490, 121581934080,
  451600776240, 451600777440, 528515537490, 1825389809365, 1827148011840,
  2728025311860, 5493163530240, 11349990156240, 11351009667360, 12890622187440,
  13427728356240, 56915033184240, 56915283084360, 72478515218115, 363653310515490,
  363653310546240, 376696523328115, 1601378892577490]

theorem check_witness : ∀ m, m < 58 → m ≠ 4 →
    let k := witnesses.getD m 0
    0 < k ∧ k + 9 < 5^24 ∧
      k + 9 - dsf 24 (k+9) <
        4 * (2 + ((choices.take m).map (fun d => k/d)).sum + k / (choices.getD m 0 - 1)) := by
  decide +kernel

/-- Exactly the candidates in the corrected recurrence. -/
def candidates (m : ℕ) : Set ℕ := {x : ℕ | 0 < x ∧ (∀ y ∈ choices.take m, y < x) ∧
    Admissible (choices.take m ++ [x])}

theorem least_choice (valid : Admissible choices) (m : ℕ) (hm : m < 58) :
    sInf (candidates m) = choices.getD m 0 := by
  have mem : choices.getD m 0 ∈ candidates m := by
    refine ⟨(increasing m hm).1, (increasing m hm).2, ?_⟩
    rw [← take_step m hm]
    exact prefix_valid valid _
  apply le_antisymm (Nat.sInf_le mem)
  obtain ⟨hx, hprev, hadm⟩ := (show sInf (candidates m) ∈ candidates m from Nat.sInf_mem ⟨_, mem⟩)
  by_cases h4 : m = 4
  · subst m
    have h := hprev 241 (by decide +kernel)
    change 242 ≤ sInf (candidates 4)
    omega
  by_contra! hsmall
  obtain ⟨hk, hsize, hw⟩ := check_witness m hm h4
  generalize witnesses.getD m 0 = k at *
  have hdiv := le4_of_dvd _ _ (hadm k hk)
  rw [List.map_append, List.sum_append] at hdiv
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hdiv
  rw [dsf_eq 24 _ hsize] at hw
  have hmono : k / (choices.getD m 0 - 1) ≤ k / sInf (candidates m) :=
    Nat.div_le_div_left (by omega) hx
  omega

theorem prefix_eq (valid : Admissible choices) (m : ℕ) (hm : m ≤ 58) :
    f m = choices.take m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [f, ih (by omega)]
    change choices.take m ++ [sInf (candidates m)] = choices.take (m+1)
    rw [least_choice valid m (by omega), take_step m (by omega)]

theorem value_at_58 (valid : ∀ n, 10 ≤ n → Good n) : a 58 = 533792964192497 := by
  unfold a
  rw [prefix_eq (admissible valid) 58 le_rfl]
  rfl

end StrictFactorial
