import Mathlib.Tactic

/-! Stability of a polymatroid realizing a spanning-set access structure.
The rank hypotheses below are the two hyperplane witness properties of a
loopless finite matroid and existence of a full basis of cardinality R.
g and gs give the polymatroid values without and with the secret. -/
namespace CsirmazAudit

variable {P : Type} [Fintype P] [DecidableEq P]

omit [Fintype P] in
private theorem extend_bound (f : Finset P → ℝ) (A D : Finset P) (c : ℝ)
    (step : ∀ T i, A ⊆ T → i ∉ T → f (insert i T) ≤ f T + c) :
    f (A ∪ D) ≤ f A + ((D \ A).card : ℝ) * c := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    by_cases h : i ∈ A
    · simpa [Finset.union_insert, Finset.insert_eq_of_mem,
        Finset.mem_union_left D h, Finset.insert_sdiff_of_mem _ h] using ih
    · have hn : i ∉ A ∪ D := by simp [h, hi]
      have hc : i ∉ D \ A := fun ht => hi (Finset.mem_sdiff.mp ht).1
      have inc := step (A ∪ D) i Finset.subset_union_left hn
      rw [Finset.union_insert, Finset.insert_sdiff_of_notMem _ h, Finset.card_insert_of_notMem hc]
      push_cast
      linarith

theorem rank_stability (r : Finset P → ℕ) (g gs : Finset P → ℝ) (R : ℕ) (δ : ℝ)
    (zero_r : r ∅ = 0) (zero_g : g ∅ = 0)
    (unit_r : ∀ A i, r (insert i A) = r A ∨ r (insert i A) = r A + 1)
    (pivot : ∀ A i, r (insert i A) = r A + 1 → ∃ H, A ⊆ H ∧ r H ≠ R ∧ r (insert i H) = R)
    (basis : ∃ B, B.card = R ∧ r B = R ∧ ∀ i ∉ B,
      ∃ H, H ⊆ B ∧ r H ≠ R ∧ r (insert i H) = R)
    (full : r Finset.univ = R)
    (mon : Monotone g) (with_secret : ∀ A, g A ≤ gs A)
    (realizes : ∀ A, gs A = g A + if r A = R then 0 else 1)
    (diminish : ∀ A B i, A ⊆ B → g (insert i B) - g B ≤ g (insert i A) - g A)
    (diminish_s : ∀ A B i, A ⊆ B → gs (insert i B) - gs B ≤ gs (insert i A) - gs A)
    (mon_s : Monotone gs) (share : ∀ A i, g (insert i A) ≤ g A + (1 + δ)) :
    ∀ A, 0 ≤ g A - r A ∧ g A - r A ≤ Fintype.card P * δ := by
  have pivotal (H : Finset P) (i : P) (hn : r H ≠ R) (hy : r (insert i H) = R) :
      1 ≤ g (insert i H) - g H ∧ gs (insert i H) - gs H ≤ δ := by
    have mono := mon_s (Finset.subset_insert i H)
    have cap := share H i
    rw [realizes H, realizes (insert i H), if_neg hn, if_pos hy] at mono ⊢
    constructor <;> linarith
  let err (A : Finset P) := g A - (r A : ℝ)
  have inc (A : Finset P) (i : P) : err A ≤ err (insert i A) := by
    rcases unit_r A i with h | h
    · simp only [err, h]
      linarith [mon (Finset.subset_insert i A)]
    · obtain ⟨H, hAH, hn, hy⟩ := pivot A i h
      have bound := (pivotal H i hn hy).1
      have dim := diminish A H i hAH
      simp only [err, h, Nat.cast_add, Nat.cast_one]
      linarith
  have monotone_err : Monotone err := by
    intro A T hAT
    have ext := extend_bound (fun U => -err U) A T 0 (fun U i _ _ => by linarith [inc U i])
    rw [Finset.union_eq_right.mpr hAT] at ext
    linarith
  obtain ⟨B, hcard, hB, exch⟩ := basis
  have basecap := extend_bound g ∅ B (1+δ) (fun U i _ _ => share U i)
  simp [zero_g, hcard] at basecap
  have tail (T : Finset P) (i : P) (hBT : B ⊆ T) (hi : i ∉ T) :
      g (insert i T) ≤ g T + δ := by
    obtain ⟨H, hHB, hn, hy⟩ := exch i (fun h => hi (hBT h))
    have d := diminish_s H B i hHB
    have p := (pivotal H i hn hy).2
    have withS := with_secret (insert i B)
    have gB := realizes B
    rw [if_pos hB, add_zero] at gB
    have dt := diminish B T i hBT
    linarith
  have allcap := extend_bound g B Finset.univ δ tail
  rw [Finset.union_eq_right.mpr (Finset.subset_univ B), Finset.card_sdiff_of_subset (Finset.subset_univ B)] at allcap
  have size := Finset.card_le_card (Finset.subset_univ B)
  rw [Nat.cast_sub size, Finset.card_univ, hcard] at allcap
  intro A
  have lo := monotone_err (Finset.empty_subset A)
  have hi := monotone_err (Finset.subset_univ A)
  simp only [err, zero_r, zero_g, Nat.cast_zero, sub_zero, full] at lo hi
  exact ⟨lo, by linarith⟩

omit [Fintype P] in
/-- If the target has larger rank, one of its elements raises the current rank. -/
private theorem find_increase (r : Finset P → ℕ) (S T : Finset P)
    (mon : Monotone r)
    (dr : ∀ A B i, A ⊆ B → r (insert i B) + r A ≤ r (insert i A) + r B)
    (lt : r S < r T) : ∃ i ∈ T, r S < r (insert i S) := by
  classical
  by_contra! none
  have flat (D : Finset P) (hD : D ⊆ T) : r (S ∪ D) ≤ r S := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      have a := none i (hD (Finset.mem_insert_self _ _))
      have b := ih (Finset.Subset.trans (Finset.subset_insert _ _) hD)
      have c := dr S (S ∪ D) i Finset.subset_union_left
      rw [Finset.union_insert]
      omega
  have total := flat T Finset.Subset.rfl
  have incl := mon (Finset.subset_union_right (s₁ := S) (s₂ := T))
  omega

/-- Enlarge A inside a spanning T while preserving a rank increase at i,
until adding i completes the rank. The increasing element i may lie outside T. -/
private theorem extend_pivot (r : Finset P → ℕ) (R : ℕ) (T : Finset P) (i : P)
    (mon : Monotone r) (maxrank : r Finset.univ = R) (target : r T = R)
    (unit : ∀ A j, r (insert j A) = r A ∨ r (insert j A) = r A + 1)
    (dr : ∀ A B j, A ⊆ B → r (insert j B) + r A ≤ r (insert j A) + r B)
    (A : Finset P) (sub : A ⊆ T) (gain : r (insert i A) = r A + 1) :
    ∃ H, A ⊆ H ∧ H ⊆ T ∧ r H ≠ R ∧ r (insert i H) = R := by
  by_cases done : r (insert i A) = R
  · exact ⟨A, Finset.Subset.rfl, sub, by omega, done⟩
  · have cap := mon (Finset.subset_univ (insert i A))
    rw [maxrank] at cap
    obtain ⟨j, hj, up⟩ := find_increase r (insert i A) T mon dr (by omega)
    have diminishing := dr A (insert i A) j (Finset.subset_insert _ _)
    have step := unit A j
    have next : r (insert j A) = r A + 1 := by omega
    rw [Finset.insert_comm] at up
    have nextGain : r (insert i (insert j A)) = r (insert j A) + 1 := by
      have step' := unit (insert j A) i
      omega
    obtain ⟨H, hA, hT, hn, hy⟩ := extend_pivot r R T i mon maxrank target unit dr
      (insert j A) (Finset.insert_subset hj sub) nextGain
    exact ⟨H, (Finset.subset_insert _ _).trans hA, hT, hn, hy⟩
termination_by R - r A
decreasing_by omega

/-- Rank stability from ordinary finite rank properties and one basis.
The hypotheses on g and gs are monotonicity, diminishing returns, the share cap,
and exact privacy/reconstruction of the spanning access structure. -/
theorem rank_stability_of_rank_axioms
    (r : Finset P → ℕ) (g gs : Finset P → ℝ) (R : ℕ) (δ : ℝ)
    (rz : r ∅ = 0) (gz : g ∅ = 0) (loops : ∀ i, r {i} = 1)
    (rm : Monotone r) (full : r Finset.univ = R)
    (unit : ∀ A i, r (insert i A) = r A ∨ r (insert i A) = r A + 1)
    (dr : ∀ A B i, A ⊆ B → r (insert i B) + r A ≤ r (insert i A) + r B)
    (basis : ∃ B, B.card = R ∧ r B = R)
    (mon : Monotone g) (with_s : ∀ A, g A ≤ gs A)
    (access : ∀ A, gs A = g A + if r A = R then 0 else 1)
    (dg : ∀ A B i, A ⊆ B → g (insert i B) - g B ≤ g (insert i A) - g A)
    (ds : ∀ A B i, A ⊆ B → gs (insert i B) - gs B ≤ gs (insert i A) - gs A)
    (ms : Monotone gs) (share : ∀ A i, g (insert i A) ≤ g A + (1 + δ)) :
    ∀ A, 0 ≤ g A - r A ∧ g A - r A ≤ Fintype.card P * δ := by
  apply rank_stability r g gs R δ rz gz unit _ _ full mon with_s access dg ds ms share
  · intro A i gain
    obtain ⟨H, hA, _, hn, hy⟩ := extend_pivot r R Finset.univ i rm full full unit dr A
      (Finset.subset_univ _) gain
    exact ⟨H, hA, hn, hy⟩
  · obtain ⟨B, hc, hr⟩ := basis
    refine ⟨B, hc, hr, ?_⟩
    intro i _
    obtain ⟨H, _, hB, hn, hy⟩ := extend_pivot r R B i rm full hr unit dr ∅
      (Finset.empty_subset _) (by simpa [rz] using loops i)
    exact ⟨H, hB, hn, hy⟩

#print axioms rank_stability
#print axioms rank_stability_of_rank_axioms
end CsirmazAudit
