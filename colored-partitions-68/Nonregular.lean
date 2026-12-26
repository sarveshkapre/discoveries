module

public import ModularIteration
public import ResidueLevels

@[expose] public section

namespace CompositePartitions

private theorem powerDividesIffValuation {p k n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity hp hn

/-- Restrict the valuation sequence to indices with a multiple of eight repeated twos. -/
noncomputable def repeatedValuation (u : ℕ) : ℕ :=
  padicValNat 6 (repeatedCount (8 * u))

private theorem repeated_four_tail (u : ℕ) (hu : 2 ≤ u) :
    4 ∣ repeatedCount (8 * u) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain h | h := Nat.even_or_odd v
  · obtain ⟨a, ha⟩ := h
    have hv := (repeatedCount_seed_progressions a).1
    rw [show 8 * (2 + v) = 16 + 16 * a by omega]
    have hmod := (ZMod.natCast_eq_natCast_iff _ 4 8).mp (by simpa using hv)
    exact Nat.modEq_zero_iff_dvd.mp ((hmod.of_dvd (by decide : 4 ∣ 8)).trans (by decide))
  · obtain ⟨a, ha⟩ := h
    rw [show 8 * (2 + v) = 24 + 16 * a by omega]
    exact (by decide : 4 ∣ 8).trans
      ((ZMod.natCast_eq_zero_iff _ _).mp (repeatedCount_seed_progressions a).2)

private theorem repeated_valuation_levels (j : ℕ) :
    ∃ b M : ℕ, ∀ u ≥ M, j + 2 ≤ repeatedValuation u ↔ u ≡ b [MOD 2 ^ j] := by
  obtain ⟨b, M, hM⟩ := dyadic_residue_levels (fun u => repeatedCount (8 * u))
    ⟨2, repeated_four_tail⟩ (by
      intro s
      let r := s + 3
      let B := 2 * (r + 5) * 2 ^ s + 2
      refine ⟨B, fun u hu => ?_⟩
      rw [Nat.mul_add]
      exact repeatedCount_bit_shift r s (8 * u) (by rfl)
        (by dsimp [B] at hu; omega) (by dsimp [B] at hu; omega) (dvd_mul_right 8 u)) j
  let r := j + 2
  let B := max M (r * (r + 5))
  refine ⟨b, B, fun u hu => ?_⟩
  have hpos : 0 < repeatedCount (8 * u) := count_positive 6 (by decide) 1 _ (by decide)
  have hthree : 3 ^ r ∣ repeatedCount (8 * u) :=
    repeatedCount_three_tail r (by dsimp [r]; omega) _ (by
      have h := (le_max_right M (r * (r + 5))).trans hu
      omega)
  have hsplit : 6 ^ r ∣ repeatedCount (8 * u) ↔ 2 ^ r ∣ repeatedCount (8 * u) := by
    constructor
    · exact fun h => (pow_dvd_pow_of_dvd (by decide : 2 ∣ 6) r).trans h
    · intro h
      have hc : Nat.Coprime (2 ^ r) (3 ^ r) := (by decide : Nat.Coprime 2 3).pow _ _
      simpa only [← mul_pow, show (2 : ℕ) * 3 = 6 by decide] using
        hc.mul_dvd_of_dvd_of_dvd h hthree
  change r ≤ padicValNat 6 (repeatedCount (8 * u)) ↔ _
  rw [← powerDividesIffValuation (by decide : 6 ≠ 1) hpos.ne', hsplit]
  exact hM u ((le_max_left M _).trans hu)

theorem repeated_valuation_parity_aperiodic :
    ¬ ∃ P > 0, ∃ M : ℕ, ∀ u ≥ M,
      repeatedValuation (u + P) % 2 = repeatedValuation u % 2 := by
  classical
  choose b M h using repeated_valuation_levels
  exact parity_not_eventually_periodic repeatedValuation b (fun j => ⟨M j, h j⟩)

end CompositePartitions
