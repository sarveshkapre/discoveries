import RateThreshold

/-! Existence and rate of perfect schemes from a finite rational empirical law. -/
namespace CsirmazAudit
open Filter Topology Real

theorem empirical_primal {A P Basis Query Auth Unauth : Type}
    [Fintype A] [Fintype Basis] [Nonempty Basis] [Fintype Query] [Finite P]
    {B : Basis → Type} [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)]
    {U : Query → Type} [∀ q, Fintype (U q)] [∀ q, DecidableEq (U q)]
    {Av : Auth → Type} {Uv : Unauth → Type} [∀ u, DecidableEq (Uv u)]
    {V : P → Type} [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    (f : (b : Basis) → A → B b) (g : (q : Query) → A → U q)
    (authorized : (a : Auth) → A → Av a) (unauthorized : (u : Unauth) → A → Uv u)
    (share : (p : P) → A → V p)
    (basis_le : ∀ a, ∃ (b : Basis) (pr : Av a → B b), f b = pr ∘ authorized a)
    (unauth_le : ∀ u, ∃ (q : Query) (pr : U q → Uv u), unauthorized u = pr ∘ g q)
    {denom : ℕ} (hd : 0 < denom) (seed : Fin denom → A)
    (basisRate queryRate secretRate shareRate : ℝ)
    (hq : 0 ≤ queryRate) (hs : 0 < secretRate)
    (gap : queryRate + secretRate < basisRate)
    (hbasis : ∀ b, basisRate < empiricalEntropy (f b ∘ seed))
    (hquery : ∀ q, empiricalEntropy (g q ∘ seed) < queryRate)
    (hshare : ∀ p, empiricalEntropy (share p ∘ seed) < shareRate) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (k : ℕ) (C : Finset (TypeClass (repeatedWord seed n))) (D : Fin k → Dealer ↥C),
        2 ≤ k ∧
        secretRate * ((n : ℝ) * denom) ≤ log k ∧
        (∀ p, log (Fintype.card (TypeClass (repeatedWord (share p ∘ seed) n))) ≤
          shareRate * ((n : ℝ) * denom)) ∧
        (∀ u s t v, (D s).mass (fun x : ↥C ↦ unauthorized u ∘ x.val.val) v =
          (D t).mass (fun x : ↥C ↦ unauthorized u ∘ x.val.val) v) ∧
        (∀ a, ∃ decode : (Fin (n * denom) → Av a) → Fin k,
          ∀ s i, decode (authorized a ∘ ((D s).row i).val.val) = s) := by
  classical
  let Bn (b : Basis) (n : ℕ) := Fintype.card (TypeClass (repeatedWord (f b ∘ seed) n))
  let Un (q : Query) (n : ℕ) := Fintype.card (TypeClass (repeatedWord (g q ∘ seed) n))
  have eventually_basis : ∀ᶠ n : ℕ in atTop, ∀ b,
      exp (basisRate * ((n : ℝ) * denom)) ≤ (Bn b n : ℝ) := by
    rw [eventually_all]
    intro b
    have r := (tendsto_order.1 (repeated_typeclass_rate (f b ∘ seed))).1 _ (hbasis b)
    filter_upwards [r, eventually_gt_atTop (0 : ℕ)] with n rate hn
    have hlen : (0 : ℝ) < (n : ℝ) * denom := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
    have logle := (lt_div_iff₀ hlen).mp rate
    have nonempty : Nonempty (TypeClass (repeatedWord (f b ∘ seed) n)) :=
      ⟨⟨_, Equiv.refl _, rfl⟩⟩
    have pos : (0 : ℝ) < Bn b n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr nonempty)
    exact (Real.le_log_iff_exp_le pos).mp logle.le
  have eventually_query : ∀ᶠ n : ℕ in atTop, ∀ q, (Un q n : ℝ) ≤
      exp (queryRate * ((n : ℝ) * denom)) := by
    rw [eventually_all]
    intro q
    have r := (tendsto_order.1 (repeated_typeclass_rate (g q ∘ seed))).2 _ (hquery q)
    filter_upwards [r, eventually_gt_atTop (0 : ℕ)] with n rate hn
    have hlen : (0 : ℝ) < (n : ℝ) * denom := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
    have logle := (div_lt_iff₀ hlen).mp rate
    have nonempty : Nonempty (TypeClass (repeatedWord (g q ∘ seed) n)) :=
      ⟨⟨_, Equiv.refl _, rfl⟩⟩
    have pos : (0 : ℝ) < Un q n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr nonempty)
    exact (Real.log_le_iff_le_exp pos).mp logle.le
  have eventually_share : ∀ᶠ n : ℕ in atTop, ∀ p,
      log (Fintype.card (TypeClass (repeatedWord (share p ∘ seed) n))) ≤
        shareRate * ((n : ℝ) * denom) := by
    rw [eventually_all]
    intro p
    have r := (tendsto_order.1 (repeated_typeclass_rate (share p ∘ seed))).2 _ (hshare p)
    filter_upwards [r, eventually_gt_atTop (0 : ℕ)] with n rate hn
    exact ((div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd))).mp rate).le
  have alphabets := choose_secret_alphabet Bn Un denom hd basisRate queryRate secretRate
    hq hs gap eventually_basis eventually_query
  filter_upwards [alphabets, eventually_share] with n hK hShares
  obtain ⟨k, hk, lower, large⟩ := hK
  obtain ⟨C, D, priv, dec⟩ := typeclass_primal f g authorized unauthorized basis_le unauth_le
    (repeatedWord seed n) k (by omega) (by
      intro b
      rw [Fintype.card_sigma]
      exact large b)
  exact ⟨k, C, D, hk, lower, hShares, priv, dec⟩

#print axioms empirical_primal
end CsirmazAudit
