import PairHistory

/-!
An extension is a list of new values in reverse chronological order.
No assumption about their generation is made. A guard controls the
output at a specified new predecessor, whatever the intervening values.
-/
namespace PairCount

theorem pairs_prepend (t : ℕ) (l extra : List ℕ) :
    pairs t l ≤ pairs t (extra ++ l) := by
  induction extra with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.cons_append, pairs]
    omega

theorem mates_prepend (x t : ℕ) (l extra : List ℕ) :
    mates x t l ≤ mates x t (extra ++ l) := by
  induction extra with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.cons_append, mates]
    omega

theorem guard_at {l : List ℕ} {t : ℕ} (hl : fixed l) (h : 8 ≤ pairs t l)
    (extra : List ℕ) : 10 ≤ pairs t (t :: (extra ++ l)) := by
  have h₀ := hl.1
  have h₁ := pairs_prepend t l extra
  have h₂ := mates_prepend 0 0 l extra
  rw [pairs, zero_mates]
  omega

theorem pad {t : ℕ} (ht : 6 ≤ t) {l : List ℕ} (hl : fixed l) (b : ℕ) :
    fixed (List.replicate b (t-1) ++ l) ∧
    pairs t (List.replicate b (t-1) ++ l) = pairs t l + b := by
  induction b with
  | zero => exact ⟨hl, rfl⟩
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append]
    constructor
    · exact fixed_cons ih.1 (by omega)
    · rw [pairs, one_mates (by omega), ih.1.2, ih.2, Nat.add_assoc]

theorem attain {l : List ℕ} {t r : ℕ} (hl : fixed l) (ht : 6 ≤ t)
    (hr : pairs t l + 2 ≤ r) :
    pairs t (t :: (List.replicate (r - (pairs t l + 2)) (t-1) ++ l)) = r := by
  obtain ⟨h₁, h₂⟩ := pad ht hl (r - (pairs t l + 2))
  rw [pairs, zero_mates, h₁.1, h₂]
  omega

theorem guard_iff {l : List ℕ} {t : ℕ} (hl : fixed l) (ht : 6 ≤ t) :
    8 ≤ pairs t l ↔ ∀ extra : List ℕ, pairs t (t :: (extra ++ l)) ≠ 9 := by
  constructor
  · intro h e
    have := guard_at hl h e
    omega
  · intro h
    by_cases hh : 8 ≤ pairs t l
    · exact hh
    exfalso
    exact h _ (attain hl ht (r := 9) (by omega))

theorem sharp {l : List ℕ} {t : ℕ} (hl : fixed l) (ht : 11 ≤ t) :
    8 ≤ pairs t l ↔ ∀ extra : List ℕ, (∀ x ∈ extra, 10 ≤ x) →
      pairs t (t :: (extra ++ l)) ≠ 9 := by
  constructor
  · intro h e _
    exact (guard_iff hl (by omega)).mp h e
  · intro h
    by_cases hh : 8 ≤ pairs t l
    · exact hh
    exfalso
    apply h _ _ (attain hl (by omega) (t := t) (r := 9) (by omega))
    intro x hx
    have := (List.mem_replicate.mp hx).2
    omega

#print axioms attain
#print axioms guard_iff
#print axioms sharp

end PairCount
