import ConditionalEntropy

/-! Shannon inequalities for the finite observation model, including
submodularity and diminishing returns on all participant sets. -/
namespace CsirmazAudit
open Finset Real

theorem FiniteLaw.prob_le_one {A : Type} [Fintype A] (p : FiniteLaw A) (a : A) : p.prob a ≤ 1 :=
  (Finset.single_le_sum (f := p.prob) (fun x _ ↦ p.nonneg x) (mem_univ a)).trans_eq p.total

theorem entropy_nonnegative {A : Type} [Fintype A] (p : FiniteLaw A) :
    0 ≤ entropy p.prob :=
  Finset.sum_nonneg (fun a _ ↦ Real.negMulLog_nonneg (p.nonneg a) (p.prob_le_one a))

private theorem log_ratio_sum_le {A : Type} [Fintype A] (p q : FiniteLaw A)
    (support : ∀ a, 0 < p.prob a → 0 < q.prob a) :
    (∑ a, p.prob a * (log (q.prob a) - log (p.prob a))) ≤ 0 := by
  have each (a : A) : p.prob a * (log (q.prob a) - log (p.prob a)) ≤ q.prob a - p.prob a := by
    rcases eq_or_lt_of_le (p.nonneg a) with hp | pp
    · simpa [← hp] using q.nonneg a
    · have qp := support a pp
      rw [← log_div qp.ne' pp.ne']
      have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos qp pp)) pp.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ pp.ne'] at h
  have total := Finset.sum_le_sum (fun a (_ : a ∈ (univ : Finset A)) ↦ each a)
  rwa [Finset.sum_sub_distrib, q.total, p.total, sub_self] at total

private theorem pair_margin_fst {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (mass : A × B → ℝ) (a : A) :
    margin Prod.fst mass a = ∑ b, mass (a,b) := by
  unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro x _ ne
    simp [ne]
  · simp

private theorem pair_margin_snd {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (mass : A × B → ℝ) (b : B) :
    margin Prod.snd mass b = ∑ a, mass (a,b) := by
  unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
  · simp
  · intro x _ ne
    simp [ne]
  · simp

theorem entropy_subadditive {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : FiniteLaw (A × B)) :
    entropy p.prob ≤ entropy (margin Prod.fst p.prob) + entropy (margin Prod.snd p.prob) := by
  let u := pushLaw Prod.fst p
  let v := pushLaw Prod.snd p
  have bn (z : A × B) : p.prob z ≤ u.prob z.1 ∧ p.prob z ≤ v.prob z.2 := by
    obtain ⟨a,b⟩ := z
    change p.prob (a,b) ≤ margin Prod.fst p.prob a ∧ p.prob (a,b) ≤ margin Prod.snd p.prob b
    rw [pair_margin_fst, pair_margin_snd]
    exact ⟨Finset.single_le_sum (fun x _ ↦ p.nonneg (a,x)) (mem_univ b),
      Finset.single_le_sum (fun x _ ↦ p.nonneg (x,b)) (mem_univ a)⟩
  have pos (z : A × B) (h : 0 < p.prob z) : 0 < (u.prod v).prob z :=
    mul_pos (h.trans_le (bn z).1) (h.trans_le (bn z).2)
  have point (z : A × B) :
      p.prob z * (log ((u.prod v).prob z) - log (p.prob z)) =
        p.prob z * log (u.prob z.1) + p.prob z * log (v.prob z.2) + negMulLog (p.prob z) := by
    rcases eq_or_lt_of_le (p.nonneg z) with h | h
    · simp [← h]
    · change p.prob z * (log (u.prob z.1 * v.prob z.2) - _) = _
      rw [log_mul (h.trans_le (bn z).1).ne' (h.trans_le (bn z).2).ne']
      simp only [negMulLog]
      ring
  have f : (∑ z, p.prob z * log (u.prob z.1)) = -entropy u.prob := by
    rw [Fintype.sum_prod_type]
    simp only [entropy, negMulLog, ← Finset.sum_neg_distrib, neg_mul, neg_neg, ← Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    change _ = margin Prod.fst p.prob a * _
    rw [pair_margin_fst]
  have s : (∑ z, p.prob z * log (v.prob z.2)) = -entropy v.prob := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [entropy, negMulLog, ← Finset.sum_neg_distrib, neg_mul, neg_neg, ← Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    change _ = margin Prod.snd p.prob b * _
    rw [pair_margin_snd]
  have bound := log_ratio_sum_le p (u.prod v) pos
  simp only [point, Finset.sum_add_distrib, f, s] at bound
  change entropy p.prob ≤ entropy u.prob + entropy v.prob
  unfold entropy at bound ⊢
  linarith

theorem entropy_joint_le {T A B : Type} [Fintype T] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (D : FiniteLaw T) (f : T → A) (g : T → B) :
    entropy (margin (fun row ↦ (f row,g row)) D.prob) ≤ entropy (margin f D.prob) + entropy (margin g D.prob) := by
  have law := entropy_subadditive (pushLaw (fun row ↦ (f row,g row)) D)
  change entropy (margin (fun row ↦ (f row,g row)) D.prob) ≤
    entropy (margin Prod.fst (margin (fun row ↦ (f row,g row)) D.prob)) +
      entropy (margin Prod.snd (margin (fun row ↦ (f row,g row)) D.prob)) at law
  rwa [margin_comp, margin_comp] at law

theorem ObservationLaw.profile_union {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S T : Finset P) : D.profile (S ∪ T) =
      entropy (margin (fun row ↦ (D.restrict S row,D.restrict T row)) D.law.prob) := by
  let e : ((i : (S ∪ T : Finset P)) → D.Alphabet i.val) ↪
      (((i : S) → D.Alphabet i.val) × ((i : T) → D.Alphabet i.val)) :=
    ⟨fun z ↦ (fun i ↦ z ⟨i.val, mem_union_left _ i.property⟩,
      fun i ↦ z ⟨i.val, mem_union_right _ i.property⟩), fun x y eq ↦ by
      funext ⟨i,hi⟩
      rcases mem_union.mp hi with h | h
      · exact congrFun (congrArg Prod.fst eq) ⟨i,h⟩
      · exact congrFun (congrArg Prod.snd eq) ⟨i,h⟩⟩
  exact (entropy_margin_embedding (D.restrict (S ∪ T)) e D.law.prob).symm

noncomputable def ObservationLaw.conditionOn {P : Type} (D : ObservationLaw P) (T : Finset P)
    (value : (i : T) → D.Alphabet i.val) : ObservationLaw P :=
  { D with law := D.law.condition (D.restrict T) value }

theorem ObservationLaw.profile_union_chain {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S T : Finset P) : D.profile (S ∪ T) - D.profile T =
      ∑ c, margin (D.restrict T) D.law.prob c * (D.conditionOn T c).profile S := by
  rw [D.profile_union]
  unfold ObservationLaw.profile
  rw [entropy_chain, add_sub_cancel_left]
  rfl

theorem ObservationLaw.profile_mono {P : Type} [DecidableEq P] (D : ObservationLaw P) :
    Monotone D.profile := by
  intro S T incl
  have chain := D.profile_union_chain T S
  rw [Finset.union_eq_left.mpr incl] at chain
  apply sub_nonneg.mp
  rw [chain]
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg
    ((pushLaw (D.restrict S) D.law).nonneg c)
    (entropy_nonnegative (pushLaw (D.restrict T) (D.conditionOn S c).law))

theorem ObservationLaw.profile_submod {P : Type} [DecidableEq P] (D : ObservationLaw P)
    (S T : Finset P) :
    D.profile (S ∪ T) + D.profile (S ∩ T) ≤ D.profile S + D.profile T := by
  let C := S ∩ T
  have cU := D.profile_union_chain (S ∪ T) C
  have cS := D.profile_union_chain S C
  have cT := D.profile_union_chain T C
  have l : C ⊆ S := inter_subset_left
  have r : C ⊆ T := inter_subset_right
  rw [Finset.union_eq_left.mpr (l.trans subset_union_left)] at cU
  rw [Finset.union_eq_left.mpr l] at cS
  rw [Finset.union_eq_left.mpr r] at cT
  have bound : (∑ c, margin (D.restrict C) D.law.prob c * (D.conditionOn C c).profile (S ∪ T)) ≤
      ∑ c, margin (D.restrict C) D.law.prob c *
        ((D.conditionOn C c).profile S + (D.conditionOn C c).profile T) := by
    apply Finset.sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ ((pushLaw (D.restrict C) D.law).nonneg c)
    rw [ObservationLaw.profile_union]
    exact entropy_joint_le _ _ _
  simp only [mul_add, Finset.sum_add_distrib] at bound
  rw [← cU, ← cS, ← cT] at bound
  linarith

theorem ObservationLaw.profile_empty {P : Type} [DecidableEq P] (D : ObservationLaw P) :
    D.profile ∅ = 0 := by
  letI : Unique ((i : (∅ : Finset P)) → D.Alphabet i.val) := Pi.uniqueOfIsEmpty _
  unfold ObservationLaw.profile entropy
  rw [Fintype.sum_unique]
  have v : margin (D.restrict ∅) D.law.prob default = 1 := by
    unfold margin
    simpa only [Subsingleton.elim (D.restrict ∅ _) default, if_true] using D.law.total
  simp [v]

#print axioms ObservationLaw.profile_mono
#print axioms ObservationLaw.profile_submod
end CsirmazAudit
