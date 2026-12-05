import EmpiricalApprox

/-! Entropy of the actual finite scheme produced by a family of dealers:
uniform secret, exact marginals, and an alphabet upper bound. -/
namespace CsirmazAudit
open Real

theorem margin_total {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B)
    (p : A → ℝ) : ∑ b, margin f p b = ∑ a, p a := by
  unfold margin
  rw [Finset.sum_comm]
  simp

noncomputable def pushLaw {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : FiniteLaw A) : FiniteLaw B :=
  ⟨margin f p.prob, fun _ ↦ Finset.sum_nonneg (fun a _ ↦ by
    split <;> simp [p.nonneg]), (margin_total f p.prob).trans p.total⟩

theorem entropy_le_log_card {A : Type} [Fintype A] (p : FiniteLaw A) :
    entropy p.prob ≤ log (Fintype.card A) := by
  have npos : 0 < Fintype.card A := by
    by_contra! eq
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero eq)
    simpa using p.total
  let n : ℝ := Fintype.card A
  have hn : 0 < n := Nat.cast_pos.mpr npos
  have point (a : A) : negMulLog (n * p.prob a) ≤ 1 - n * p.prob a :=
    Real.negMulLog_le_one_sub_self (mul_nonneg hn.le (p.nonneg a))
  have total := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) ↦ point a)
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, p.total, one_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  change negMulLog n + n * entropy p.prob ≤ n - n at total
  rw [Real.negMulLog] at total
  by_contra! gt
  nlinarith [mul_pos hn (sub_pos.mpr gt)]

theorem entropy_uniform (k : ℕ) (hk : 0 < k) :
    entropy (fun _ : Fin k ↦ 1 / (k : ℝ)) = log k := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  simp only [entropy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.negMulLog, Real.log_div one_ne_zero h, Real.log_one]
  field_simp
  ring

namespace Dealer

variable {Row : Type} {k : ℕ} (D : Fin k → Dealer Row)

noncomputable def joint (hk : 0 < k) : FiniteLaw (Σ s, (D s).Seed) where
  prob x := (D x.1).weight x.2 / k
  nonneg x := div_nonneg ((D x.1).nonneg x.2) (Nat.cast_nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.sum_div, Dealer.normalized, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem joint_view_mass {V : Type} [DecidableEq V] (hk : 0 < k) (view : Row → V)
    (s : Fin k) (v : V) :
    margin (fun x : Σ t, (D t).Seed ↦ (x.1, view ((D x.1).row x.2)))
      (joint D hk).prob (s,v) = (D s).mass view v / k := by
  classical
  unfold margin
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single s]
  · unfold mass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases eq : view ((D s).row i) = v <;> simp [eq, joint]
  · intro t _ ht
    simp [ht]
  · simp

theorem joint_secret_mass (hk : 0 < k) (s : Fin k) :
    margin (fun x : Σ t, (D t).Seed ↦ x.1) (joint D hk).prob s = 1 / (k : ℝ) := by
  classical
  unfold margin
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · simp only [joint, if_true, ← Finset.sum_div, Dealer.normalized]
  · intro t _ ht
    simp [ht]
  · simp

theorem independence {V : Type} [DecidableEq V] (hk : 0 < k) (view : Row → V)
    (same : ∀ s t v, (D s).mass view v = (D t).mass view v) (s : Fin k) (v : V) :
    margin (fun x : Σ t, (D t).Seed ↦ (x.1, view ((D x.1).row x.2)))
      (joint D hk).prob (s,v) =
    margin (fun x : Σ t, (D t).Seed ↦ x.1) (joint D hk).prob s *
    margin (fun x : Σ t, (D t).Seed ↦ view ((D x.1).row x.2)) (joint D hk).prob v := by
  rw [joint_view_mass, joint_secret_mass]
  have viewed : margin (fun x : Σ t, (D t).Seed ↦ view ((D x.1).row x.2))
      (joint D hk).prob v = (D s).mass view v := by
    unfold margin
    rw [Fintype.sum_sigma]
    have piece (t : Fin k) :
        (∑ i : (D t).Seed, if view ((D t).row i) = v then (joint D hk).prob ⟨t,i⟩ else 0) =
        (D t).mass view v / k := by
      rw [mass, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases b : view ((D t).row i) = v <;> simp [b, joint]
    simp only [piece, same _ s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [viewed]
  ring

theorem joint_secret_entropy (hk : 0 < k) :
    entropy (margin (fun x : Σ t, (D t).Seed ↦ x.1) (joint D hk).prob) = log k := by
  rw [show (margin (fun x : Σ t, (D t).Seed ↦ x.1) (joint D hk).prob) =
    (fun _ : Fin k ↦ 1 / (k : ℝ)) from funext (joint_secret_mass D hk)]
  exact entropy_uniform k hk

theorem joint_share_entropy {V : Type} [Fintype V] [DecidableEq V]
    (hk : 0 < k) (view : Row → V) :
    entropy (margin (fun x : Σ t, (D t).Seed ↦ view ((D x.1).row x.2)) (joint D hk).prob) ≤
    log (Fintype.card V) :=
  entropy_le_log_card (pushLaw _ (joint D hk))

end Dealer

#print axioms entropy_le_log_card
#print axioms Dealer.joint_view_mass
#print axioms Dealer.independence
#print axioms Dealer.joint_secret_entropy
#print axioms Dealer.joint_share_entropy
end CsirmazAudit
