import FiniteEntropy

/-! Passing from finite probability laws to the word-based rank approximation
in RankPrimal. Each law is rounded on its own finite joint alphabet. -/
namespace CsirmazAudit
open Filter Topology Real

theorem empirical_entropy_eq {A : Type} [Fintype A] [DecidableEq A] {d : ℕ}
    (hd : 0 < d) (w : Fin d → A) :
    empiricalEntropy w = entropy (fun a ↦ (Fintype.card {i // w i = a} : ℝ) / d) := by
  classical
  let c (a : A) : ℕ := Fintype.card {i // w i = a}
  have total : (∑ a, (c a : ℝ)) = d := by
    exact_mod_cast (show ∑ a, c a = d by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv w), Fintype.card_fin])
  have pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  change ((d : ℝ) * log d - ∑ a, (c a : ℝ) * log (c a)) / d =
    ∑ a, negMulLog ((c a : ℝ) / d)
  have each (a : A) : negMulLog ((c a : ℝ) / d) =
      ((c a : ℝ) * log d - (c a : ℝ) * log (c a)) / d := by
    by_cases zero : c a = 0
    · simp [zero]
    · have cn : (c a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr zero
      rw [negMulLog, log_div cn pos.ne']
      ring
  simp only [each, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, total]

noncomputable def enumerateCounts {A : Type} [Fintype A] (c : A → ℕ) :
    (Σ a, Fin (c a)) ≃ Fin (∑ a, c a) :=
  (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]))

noncomputable def wordOfCounts {A : Type} [Fintype A] (c : A → ℕ) :
    Fin (∑ a, c a) → A := fun i ↦ ((enumerateCounts c).symm i).1

theorem word_counts {A B : Type} [Fintype A] [DecidableEq B] (c : A → ℕ) (f : A → B) (b : B) :
    Fintype.card {i // (f ∘ wordOfCounts c) i = b} = ∑ a, if f a = b then c a else 0 := by
  classical
  let e : {i // (f ∘ wordOfCounts c) i = b} ≃ {j : Σ a, Fin (c a) // f j.1 = b} :=
    (enumerateCounts c).symm.subtypeEquiv (fun _ ↦ Iff.rfl)
  let e' : {j : Σ a, Fin (c a) // f j.1 = b} ≃ (Σ a : {a : A // f a = b}, Fin (c a.val)) :=
    { toFun := fun j ↦ ⟨⟨j.val.1, j.property⟩, j.val.2⟩
      invFun := fun j ↦ ⟨⟨j.1.val, j.2⟩, j.1.property⟩
      left_inv := by rintro ⟨⟨x,i⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨x,h⟩,i⟩; rfl }
  rw [Fintype.card_congr (e.trans e'), Fintype.card_sigma]
  simp only [Fintype.card_fin, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun a ↦ f a = b))
    (fun a ↦ by simp) c).symm

theorem empirical_entropy_rounded {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (law : FiniteLaw A) (n : ℕ) (f : A → B) (hd : 0 < roundedDenom law n) :
    empiricalEntropy (f ∘ wordOfCounts (roundedCount law n)) =
      entropy (margin f (roundedMass law n)) := by
  have hd' : 0 < ∑ a, roundedCount law n a := hd
  rw [empirical_entropy_eq hd' (f ∘ wordOfCounts (roundedCount law n))]
  unfold entropy
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  change (Fintype.card {i // (f ∘ wordOfCounts (roundedCount law n)) i = b} : ℝ) /
    (∑ a, roundedCount law n a : ℕ) = margin f (roundedMass law n) b
  rw [word_counts (roundedCount law n) f b, Nat.cast_sum, margin, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases eq : f x = b <;> simp [roundedMass, eq, roundedDenom]

/-- The finite-law definition of the almost-entropic cone, restricted to
normalized approximations of a finite rank vector. -/
def FiniteLawRankApproximable {P : Type} [Fintype P] [DecidableEq P]
    (rank : Finset P → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (alphabet : ℕ) (scale : ℝ) (law : FiniteLaw (P → Fin alphabet)),
    0 < scale ∧ ∀ S : Finset P,
    |entropy (margin (restrictRow S) law.prob) - (rank S : ℝ) * scale| < ε * scale

theorem rank_approximation_of_laws {P : Type} [Fintype P] [DecidableEq P]
    (rank : Finset P → ℕ) (laws : FiniteLawRankApproximable rank) : RankApproximable rank := by
  classical
  intro ε hε
  obtain ⟨a, scale, law, positive, bounds⟩ := laws (ε / 2) (half_pos hε)
  have nonempty : Nonempty (P → Fin a) := by
    by_contra! empty
    let : IsEmpty (P → Fin a) := empty
    simpa using law.total
  have hd (n : ℕ) : 0 < roundedDenom law n := by
    let : Nonempty (P → Fin a) := nonempty
    unfold roundedDenom
    exact Finset.sum_pos (fun _ _ ↦ Nat.succ_pos _) Finset.univ_nonempty
  have nearby : ∀ᶠ n : ℕ in atTop, ∀ S : Finset P,
      |entropy (margin (restrictRow S) (roundedMass law n)) -
        entropy (margin (restrictRow S) law.prob)| < (ε / 2) * scale := by
    rw [eventually_all]
    intro S
    have converges := marginal_entropy_tendsto (restrictRow S) (roundedMass law) law.prob
      (roundedMass_tendsto law)
    have radius : 0 < ε / 2 * scale := mul_pos (half_pos hε) positive
    have lo := (tendsto_order.1 converges).1 _ (sub_lt_self _ radius)
    have hi := (tendsto_order.1 converges).2 _ (lt_add_of_pos_right _ radius)
    filter_upwards [lo, hi] with n hl hh
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨n, hn⟩ := nearby.exists
  refine ⟨a, roundedDenom law n, scale, wordOfCounts (roundedCount law n), hd n, positive, ?_⟩
  intro S
  change |empiricalEntropy (restrictRow S ∘ wordOfCounts (roundedCount law n)) -
    (rank S : ℝ) * scale| < ε * scale
  rw [empirical_entropy_rounded law n (restrictRow S) (hd n)]
  have a := hn S
  have b := bounds S
  rw [abs_lt] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

#print axioms rank_approximation_of_laws
end CsirmazAudit
