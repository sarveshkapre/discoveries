import ShannonFinite

/-! Glue two marginals that share a conditioning variable by taking the
product of their conditional laws at every value of that variable. -/
namespace CsirmazAudit
open Finset Real

noncomputable def FiniteLaw.mix {A C : Type} [Fintype A] [Fintype C]
    (w : FiniteLaw C) (u : C → FiniteLaw A) : FiniteLaw (A × C) :=
  ⟨fun z ↦ w.prob z.2 * (u z.2).prob z.1, fun z ↦ mul_nonneg (w.nonneg _) ((u _).nonneg _), by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.mul_sum, FiniteLaw.total, mul_one]⟩

theorem entropy_mix {A C : Type} [Fintype A] [Fintype C] (w : FiniteLaw C) (u : C → FiniteLaw A) :
    entropy (w.mix u).prob = entropy w.prob + ∑ c, w.prob c * entropy (u c).prob := by
  unfold entropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [FiniteLaw.mix, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, FiniteLaw.total, one_mul]

noncomputable def glue {R A B C : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (D : FiniteLaw R) (f : R → A) (g : R → B) (k : R → C) : FiniteLaw ((A × B) × C) :=
  (pushLaw k D).mix (fun c ↦ (pushLaw f (D.condition k c)).prod (pushLaw g (D.condition k c)))

theorem glue_left {R A B C : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (D : FiniteLaw R) (f : R → A) (g : R → B) (k : R → C) :
    margin (fun z : (A × B) × C ↦ (z.1.1,z.2)) (glue D f g k).prob =
      margin (fun row ↦ (f row,k row)) D.prob := by
  funext ⟨a,c⟩
  conv_lhs => unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp only [Prod.mk.injEq, if_true]
      let w := pushLaw k D
      let u := pushLaw f (D.condition k c)
      let v := pushLaw g (D.condition k c)
      change (∑ b, w.prob c * (u.prob a * v.prob b)) = margin (fun row ↦ (f row,k row)) D.prob (a,c)
      rw [conditional_margin, ← Finset.mul_sum]
      simp only [← Finset.mul_sum, v.total, mul_one]
      rfl
    · intro x _ neq
      simp [neq]
    · simp
  · intro x _ neq
    simp [neq]
  · simp

theorem glue_right {R A B C : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (D : FiniteLaw R) (f : R → A) (g : R → B) (k : R → C) :
    margin (fun z : (A × B) × C ↦ (z.1.2,z.2)) (glue D f g k).prob =
      margin (fun row ↦ (g row,k row)) D.prob := by
  funext ⟨b,c⟩
  conv_lhs => unfold margin
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
  · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
    · simp only [Prod.mk.injEq, if_true]
      let w := pushLaw k D
      let u := pushLaw f (D.condition k c)
      let v := pushLaw g (D.condition k c)
      change (∑ a, w.prob c * (u.prob a * v.prob b)) = margin (fun row ↦ (g row,k row)) D.prob (b,c)
      rw [conditional_margin, ← Finset.mul_sum, ← Finset.sum_mul, u.total, one_mul]
      rfl
    · intro x _ neq
      simp [neq]
    · simp
  · intro x _ neq
    simp [neq]
  · simp

theorem entropy_glue {R A B C : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (D : FiniteLaw R) (f : R → A) (g : R → B) (k : R → C) :
    entropy (glue D f g k).prob + entropy (margin k D.prob) =
      entropy (margin (fun row ↦ (f row,k row)) D.prob) +
      entropy (margin (fun row ↦ (g row,k row)) D.prob) := by
  unfold glue
  rw [entropy_mix, entropy_chain D f k, entropy_chain D g k]
  have eq (c : C) : entropy ((pushLaw f (D.condition k c)).prod (pushLaw g (D.condition k c))).prob =
    entropy (margin f (D.condition k c).prob) + entropy (margin g (D.condition k c).prob) :=
    entropy_prod _ _ (pushLaw f (D.condition k c)).total (pushLaw g (D.condition k c)).total
  simp only [eq, mul_add, Finset.sum_add_distrib]
  change entropy (margin k D.prob) + (_ + _) + entropy (margin k D.prob) = _
  simp only [pushLaw]
  ring

#print axioms glue_left
#print axioms glue_right
#print axioms entropy_glue
end CsirmazAudit
