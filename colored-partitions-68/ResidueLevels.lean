module

public import RepeatedTwo

@[expose] public section

namespace CompositePartitions

private theorem progression_modEq (f : ℕ → ℕ) (d e M seed : ℕ) (hs : M ≤ seed)
    (step : ∀ u ≥ M, f (u + d) ≡ f u + e [MOD e * 2]) (a : ℕ) :
    f (seed + d * a) ≡ f seed + e * a [MOD e * 2] := by
  induction a with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using Nat.ModEq.refl (f seed)
  | succ a ih =>
      rw [Nat.mul_succ d a, ← Nat.add_assoc, Nat.mul_succ e a, ← Nat.add_assoc]
      exact (step _ (hs.trans (Nat.le_add_right _ _))).trans (ih.add_right e)

/-- An eventual next-bit flip along each dyadic progression gives one eventual
residue class for each divisibility threshold. -/
theorem dyadic_residue_levels (f : ℕ → ℕ)
    (initial : ∃ M, ∀ u ≥ M, 4 ∣ f u)
    (flip : ∀ j : ℕ, ∃ M, ∀ u ≥ M,
      f (u + 2 ^ j) ≡ f u + 2 ^ (j + 2) [MOD 2 ^ (j + 3)]) :
    ∀ j : ℕ, ∃ b M : ℕ, ∀ u ≥ M,
      2 ^ (j + 2) ∣ f u ↔ u ≡ b [MOD 2 ^ j] := by
  intro j
  induction j with
  | zero =>
      obtain ⟨M, hM⟩ := initial
      exact ⟨0, M, fun u hu => ⟨fun _ => by simp [Nat.ModEq, Nat.mod_one], fun _ => hM u hu⟩⟩
  | succ j ih =>
      obtain ⟨b, M₀, old⟩ := ih
      obtain ⟨M₁, hstep⟩ := flip j
      let d := (2 : ℕ) ^ j
      let e := (2 : ℕ) ^ (j + 2)
      have hd : 0 < d := pow_pos (by decide : 0 < (2 : ℕ)) _
      have he : 0 < e := pow_pos (by decide : 0 < (2 : ℕ)) _
      have step (u : ℕ) (hu : M₁ ≤ u) : f (u + d) ≡ f u + e [MOD e * 2] := by
        exact hstep u hu
      let start := b + d * (M₀ + M₁ + 1)
      have hstart : M₀ + M₁ ≤ start := by
        have hmul := Nat.mul_le_mul_right (M₀ + M₁ + 1) (show 1 ≤ d by omega)
        dsimp only [start]
        omega
      have hstart_mod : start ≡ b [MOD d] := by
        exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl b)
      obtain ⟨seed, hs₀, hs₁, hseed_mod, hseed⟩ :
          ∃ seed, M₀ ≤ seed ∧ M₁ ≤ seed ∧ seed ≡ b [MOD d] ∧ (e * 2) ∣ f seed := by
        by_cases h : e * 2 ∣ f start
        · exact ⟨start, by omega, by omega, hstart_mod, h⟩
        have hdiv := (old start (by omega)).mpr hstart_mod
        obtain ⟨a, ha⟩ : ∃ a : ℕ, f start = e * a := hdiv
        have hodd : Odd a := by
          obtain h' | h' := Nat.even_or_odd a
          · exfalso
            apply h
            rw [ha, Nat.mul_dvd_mul_iff_left he]
            obtain ⟨v, hv⟩ := h'
            exact ⟨v, by omega⟩
          · exact h'
        refine ⟨start + d, by omega, by omega, ?_, ?_⟩
        · exact (Nat.add_modulus_modEq_iff.mpr hstart_mod)
        apply ((step start (by omega)).dvd_iff (dvd_refl _)).mpr
        rw [ha, ← mul_add_one, Nat.mul_dvd_mul_iff_left he]
        obtain ⟨v, hv⟩ := hodd
        exact ⟨v + 1, by omega⟩
      refine ⟨seed, seed, fun u hu => ?_⟩
      have hpow : (2 : ℕ) ^ (j + 1 + 2) = e * 2 := rfl
      change 2 ^ (j + 1 + 2) ∣ f u ↔ u ≡ seed [MOD d * 2]
      rw [hpow]
      by_cases hlow : u ≡ b [MOD d]
      · have hcon := hseed_mod.trans hlow.symm
        obtain ⟨a, hEq⟩ := (Nat.modEq_iff_exists_eq_add hu).mp hcon
        have hf := progression_modEq f d e M₁ seed hs₁ step a
        have hz : f seed + e * a ≡ e * a [MOD e * 2] := by
          simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hseed).add_right (e * a)
        have hdiv : (e * 2) ∣ f u ↔ 2 ∣ a := by
          rw [hEq, (hf.trans hz).dvd_iff (dvd_refl _), Nat.mul_dvd_mul_iff_left he]
        have hres : u ≡ seed [MOD d * 2] ↔ 2 ∣ a := by
          rw [hEq, Nat.add_modEq_left_iff, Nat.mul_dvd_mul_iff_left hd]
        exact hdiv.trans hres.symm
      · exact ⟨fun h => False.elim (hlow ((old u (hs₀.trans hu)).mp
          ((dvd_mul_right e 2).trans h))),
          fun h => False.elim (hlow ((h.of_dvd (dvd_mul_right d 2)).trans hseed_mod))⟩

end CompositePartitions
