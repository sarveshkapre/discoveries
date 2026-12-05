import EmpiricalPrimal

/-! Near-ideal perfect schemes from empirical entropy approximations of ranks.
The hypothesis is normalized approximation by finite empirical laws. No
properties of the dealer are assumed. -/
namespace CsirmazAudit
open Filter Topology Real

def restrictRow {P : Type} {a : ℕ} (S : Finset P) (x : P → Fin a) : S → Fin a :=
  fun i ↦ x i.val

def RankApproximable {P : Type} [Fintype P] [DecidableEq P] (rank : Finset P → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (alphabet denom : ℕ) (scale : ℝ) (seed : Fin denom → P → Fin alphabet),
    0 < denom ∧ 0 < scale ∧ ∀ S : Finset P,
    |empiricalEntropy (restrictRow S ∘ seed) - (rank S : ℝ) * scale| < ε * scale

/-- The single participant view is equivalent to restriction to a singleton. -/
private theorem singleton_entropy {P : Type} [DecidableEq P] {a denom : ℕ}
    (seed : Fin denom → P → Fin a) (p : P) :
    empiricalEntropy (fun i ↦ seed i p) = empiricalEntropy (restrictRow {p} ∘ seed) := by
  classical
  let v : (({p} : Finset P) → Fin a) ≃ Fin a :=
    { toFun := fun f ↦ f ⟨p, Finset.mem_singleton_self p⟩
      invFun := fun v _ ↦ v
      left_inv := fun f ↦ by
        funext i
        have eq : i = ⟨p, Finset.mem_singleton_self p⟩ :=
          Subtype.ext (Finset.mem_singleton.mp i.property)
        exact congrArg f eq.symm
      right_inv := fun _ ↦ rfl }
  have hv (i : Fin denom) : v ((restrictRow {p} ∘ seed) i) = seed i p := rfl
  unfold empiricalEntropy
  congr 1
  apply congrArg (fun x : ℝ ↦ (denom : ℝ) * log denom - x)
  refine (Fintype.sum_equiv v.symm _ _ fun x ↦ ?_)
  have count : Fintype.card {i // seed i p = x} =
      Fintype.card {i // (restrictRow {p} ∘ seed) i = v.symm x} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    rw [← hv i]
    exact v.eq_symm_apply.symm
  rw [count]

/-- Produce a perfect scheme for a spanning-set access structure at an
arbitrarily small excess over alphabet ratio one. The listed alphabet for each
participant contains every value that participant can see. -/
theorem rank_primal {P : Type} [Fintype P] [DecidableEq P]
    (rank : Finset P → ℕ) (R : ℕ) (hr : 0 < R)
    (full : rank Finset.univ = R) (cap : ∀ S, rank S ≤ R)
    (atoms : ∀ p, rank {p} ≤ 1) (approx : RankApproximable rank)
    (η : ℝ) (ηpos : 0 < η) :
    ∃ (a n k : ℕ) (C : Finset (Fin n → P → Fin a)) (D : Fin k → Dealer ↥C),
      2 ≤ k ∧
      (∀ p, log (Fintype.card (Set.range (fun x : ↥C ↦ fun j ↦ x.val j p))) ≤ (1 + η) * log k) ∧
      (∀ S : Finset P, rank S ≠ R → ∀ s t v,
        (D s).mass (fun x : ↥C ↦ restrictRow S ∘ x.val) v =
        (D t).mass (fun x : ↥C ↦ restrictRow S ∘ x.val) v) ∧
      (∀ S : Finset P, rank S = R → ∃ decode : (Fin n → S → Fin a) → Fin k,
        ∀ s i, decode (restrictRow S ∘ ((D s).row i).val) = s) := by
  classical
  let ε : ℝ := η / (2 * (4 + 3 * η))
  have εpos : 0 < ε := div_pos ηpos (by positivity)
  have εbound : ε < 1 / 3 := by dsimp [ε]; rw [div_lt_iff₀ (by positivity)]; linarith
  have εrate : 1 + ε ≤ (1 + η) * (1 - 3 * ε) := by
    have eq : ε * (2 * (4 + 3 * η)) = η := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨a, d, scale, seed, hd, hscale, bounds⟩ := approx (ε / 2) (half_pos εpos)
  let Auth := {S : Finset P // rank S = R}
  let Unauth := {S : Finset P // rank S ≠ R}
  have : Nonempty Auth := ⟨⟨Finset.univ, full⟩⟩
  let auth (S : Auth) := restrictRow (a := a) S.val
  let unauth (S : Unauth) := restrictRow (a := a) S.val
  let share (p : P) (x : P → Fin a) := x p
  let br : ℝ := ((R : ℝ) - ε) * scale
  let qr : ℝ := ((R : ℝ) - 1 + ε) * scale
  let sr : ℝ := (1 - 3 * ε) * scale
  let ar : ℝ := (1 + ε) * scale
  have hnR : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have qpos : 0 ≤ qr := mul_nonneg (by linarith) hscale.le
  have spos : 0 < sr := mul_pos (by linarith) hscale
  have gap : qr + sr < br := by dsimp [qr, sr, br]; nlinarith
  have hb (S : Auth) : br < empiricalEntropy (auth S ∘ seed) := by
    have b := (abs_lt.mp (bounds S.val)).1
    rw [S.property] at b
    change br < empiricalEntropy (restrictRow S.val ∘ seed)
    dsimp [br]
    nlinarith
  have hu (S : Unauth) : empiricalEntropy (unauth S ∘ seed) < qr := by
    have rS : rank S.val + 1 ≤ R := Nat.succ_le_of_lt (lt_of_le_of_ne (cap S.val) S.property)
    have rS' : (rank S.val : ℝ) + 1 ≤ R := by exact_mod_cast rS
    have b := (abs_lt.mp (bounds S.val)).2
    have mr := mul_le_mul_of_nonneg_right rS' hscale.le
    change empiricalEntropy (restrictRow S.val ∘ seed) < qr
    dsimp [qr]
    nlinarith
  have hv (p : P) : empiricalEntropy (share p ∘ seed) < ar := by
    change empiricalEntropy (fun i ↦ seed i p) < ar
    rw [singleton_entropy]
    have b := (abs_lt.mp (bounds {p})).2
    have h := mul_le_mul_of_nonneg_right (show (rank {p} : ℝ) ≤ 1 by exact_mod_cast atoms p) hscale.le
    dsimp [ar]
    nlinarith
  have eventual := empirical_primal auth unauth auth unauth share
    (fun S ↦ ⟨S, id, rfl⟩) (fun S ↦ ⟨S, id, rfl⟩)
    hd seed br qr sr ar qpos spos gap hb hu hv
  obtain ⟨m, h⟩ := eventual.exists
  obtain ⟨k, code, deal, hk, secret, shares, privacy, recover⟩ := h
  let C : Finset (Fin (m * d) → P → Fin a) := code.image Subtype.val
  let codeEquiv : ↥code ≃ ↥C :=
    Equiv.ofBijective (fun t ↦ ⟨t.val.val, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩)
      ⟨fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (fun q : ↥C ↦ q.val) e)), fun x ↦ by
        obtain ⟨y, hy, eq⟩ := Finset.mem_image.mp x.property
        exact ⟨⟨y, hy⟩, Subtype.ext eq⟩⟩
  let D (s : Fin k) : Dealer ↥C :=
    ⟨(deal s).Seed, (deal s).finiteSeed, (deal s).weight, codeEquiv ∘ (deal s).row,
      (deal s).nonneg, (deal s).normalized⟩
  refine ⟨a, m * d, k, C, D, hk, ?_, ?_, ?_⟩
  · intro p
    -- The map into the full projected type class forgets the proof that a share was observed.
    let embed : Set.range (fun x : ↥C ↦ fun j ↦ x.val j p) →
        TypeClass (repeatedWord (share p ∘ seed) m) := fun x ↦
      ⟨x.val, by
        obtain ⟨y, eq⟩ := x.property
        obtain ⟨z, _, hz⟩ := Finset.mem_image.mp y.property
        obtain ⟨e, he⟩ := (TypeClass.project _ (share p) z).property
        refine ⟨e, ?_⟩
        rw [← eq]
        change (fun j ↦ y.val j p) = _
        rw [← hz]
        exact he⟩
    have count := Fintype.card_le_of_injective embed
      (fun x y eq ↦ Subtype.ext (congrArg (fun q : TypeClass (repeatedWord (share p ∘ seed) m) ↦ q.val) eq))
    have positive : 0 < Fintype.card (Set.range (fun x : ↥C ↦ fun j ↦ x.val j p)) := by
      have s : Fin k := ⟨0, by omega⟩
      have nonempty : Nonempty (D s).Seed := by
        by_contra! e
        let : IsEmpty (D s).Seed := e
        simpa using (D s).normalized
      let x := (D s).row (Classical.choice nonempty)
      exact Fintype.card_pos_iff.mpr ⟨⟨_, Set.mem_range_self x⟩⟩
    have lo : log (Fintype.card (Set.range (fun x : ↥C ↦ fun j ↦ x.val j p))) ≤
        log (Fintype.card (TypeClass (repeatedWord (share p ∘ seed) m))) :=
      Real.log_le_log (Nat.cast_pos.mpr positive) (by exact_mod_cast count)
    have ar_le : ar ≤ (1 + η) * sr := by
      dsimp [ar, sr]
      nlinarith [mul_nonneg hscale.le (sub_nonneg.mpr εrate)]
    exact lo.trans ((shares p).trans
      ((mul_le_mul_of_nonneg_right ar_le (by positivity)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left secret (by positivity))))
  · intro S un s t v
    exact privacy ⟨S, un⟩ s t v
  · intro S au
    exact recover ⟨S, au⟩

#print axioms rank_primal
end CsirmazAudit
