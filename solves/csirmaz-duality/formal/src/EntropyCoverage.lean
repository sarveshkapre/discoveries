import EntropyCone

/-! A coverage profile is the scaled entropy of a single fair bit
observed by each member of the designated set. -/
namespace CsirmazAudit
open Real

def coverage {P : Type} [DecidableEq P] (A S : Finset P) : ℝ :=
  if (A ∩ S).Nonempty then 1 else 0

private noncomputable def coverageLaw {P : Type} [DecidableEq P] (A : Finset P) : ObservationLaw P where
  Row := Bool
  finiteRow := inferInstance
  law := uniformLaw Bool
  Alphabet _ := Bool
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate i b := if i ∈ A then b else false

private theorem coverage_profile {P : Type} [DecidableEq P] (A S : Finset P) :
    (coverageLaw A).profile S = log 2 * coverage A S := by
  by_cases hit : (A ∩ S).Nonempty
  · obtain ⟨i,hi⟩ := hit
    obtain ⟨hA,hS⟩ := Finset.mem_inter.mp hi
    have inj : Function.Injective ((coverageLaw A).restrict S) := by
      intro a b eq
      have v := congrFun eq (⟨i,hS⟩ : S)
      change (if i ∈ A then a else false) = (if i ∈ A then b else false) at v
      simpa [hA] using v
    let e : Bool ↪ ((i : S) → (coverageLaw A).Alphabet i.val) := ⟨_, inj⟩
    have em := entropy_margin_embedding id e (uniformLaw Bool).prob
    change (coverageLaw A).profile S = entropy (margin id (uniformLaw Bool).prob) at em
    have idm : margin id (uniformLaw Bool).prob = (uniformLaw Bool).prob := by
      funext x
      unfold margin
      simp
    rw [em, idm, uniform_entropy]
    rw [coverage, if_pos (show (A ∩ S).Nonempty from ⟨i,hi⟩), mul_one]
    rfl
  · let zeroTuple : (i : S) → (coverageLaw A).Alphabet i.val := fun _ ↦ false
    have const : (coverageLaw A).restrict S = fun _ ↦ zeroTuple := by
      funext b i
      change (if i.val ∈ A then b else false) = false
      refine if_neg ?_
      exact fun m ↦ hit ⟨i.val, Finset.mem_inter.mpr ⟨m,i.property⟩⟩
    rw [coverage, if_neg hit, mul_zero]
    unfold ObservationLaw.profile entropy
    rw [const]
    apply Finset.sum_eq_zero
    intro x _
    unfold margin
    by_cases e : zeroTuple = x
    · simp only [if_pos e, (coverageLaw A).law.total, Real.negMulLog_one]
    · simp only [if_neg e, Finset.sum_const_zero, Real.negMulLog_zero]

theorem entropyApproximable_coverage {P : Type} [DecidableEq P] (A : Finset P) :
    EntropyApproximable (coverage A) := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  intro ε he
  refine ⟨log 2, coverageLaw A, pos, fun S ↦ ?_⟩
  rw [coverage_profile, mul_comm, mul_div_cancel_right₀ _ pos.ne', sub_self, abs_zero]
  exact he

#print axioms entropyApproximable_coverage
end CsirmazAudit
