import Sharing.Grid.Drop
import Sharing.Comparison.Offline

/-! # Sharp average and maximum cost for every uniformity
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)

/-- The pair bound sums around a cycle of the colors. -/
theorem average (w : Wide r h) {D : FiniteScheme (Fin n)} (ok : D.perfect (wins (grid e))) :
    (n:ℝ)*((k+3:ℝ)/2)*D.secretEntropy ≤ ∑ v, D.shareEntropy v := by
  have two := w.many
  let : NeZero r := ⟨by omega⟩
  let one : Fin r := ⟨1,by omega⟩
  have pos : one ≠ 0 := fun eq ↦ Nat.one_ne_zero (congrArg Fin.val eq)
  let f : Fin r ≃ Fin r := Equiv.addRight one
  have ne (i : Fin r) : i ≠ f i := by
    change i ≠ i + one
    intro eq
    exact pos (add_left_cancel (eq.symm.trans (add_zero i).symm))
  have u := sum_le_sum (s:=univ) fun i _ ↦ two_parts e w ok (ne i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,
    Equiv.sum_comp f (mass e D)] at u
  have sz := Fintype.card_congr e
  rw [site_count,Fintype.card_fin] at sz
  have z : ∑ v, D.shareEntropy v = ∑ i, mass e D i := by
    rw [← Equiv.sum_comp e D.shareEntropy,Fintype.sum_prod_type]
    rfl
  have sz' : (r:ℝ)*h^(k+1) = (n:ℝ) := by exact_mod_cast sz
  rw [z,← sz']
  linarith only [u]

/-- Every site meets the degree bound in a single scheme. No policy
can improve even its mean share entropy. -/
theorem offline (w : Wide r h) :
    (∃ D : FiniteScheme (Fin n), 0 < D.secretEntropy ∧ D.perfect (wins (grid e)) ∧
      ∀ v, D.shareEntropy v ≤ (k+3:ℝ)/2 * D.secretEntropy) ∧
    (∀ D : FiniteScheme (Fin n), D.perfect (wins (grid e)) →
      (n:ℝ)*((k+3:ℝ)/2)*D.secretEntropy ≤ ∑ v, D.shareEntropy v) := by
  refine ⟨?_,fun _ p ↦ average e w p⟩
  obtain ⟨D,h,p,c⟩ := Offline.degree (valid e w)
  refine ⟨D,h,p,fun v ↦ ?_⟩
  convert c v using 1
  push_cast
  ring

end
end Layered
