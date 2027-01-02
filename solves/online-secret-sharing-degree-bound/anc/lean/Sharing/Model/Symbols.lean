import Sharing.Model.UniformDealer

/-! # Converting an alphabet bound to an entropy bound

Use the same statement for the construction and for the converse.
Neither uniformity of the packets nor a fixed public alphabet across
reports is required.
-/
namespace Hyper
open CsirmazAudit Finset
open scoped Classical
noncomputable section
variable {n d q K r : ℕ} [NeZero n] {P : Family n → Prop}

/-- A uniform key of K symbols and a saving of r symbols from dK.
The alphabet bound holds on each possible report of each admitted family. -/
def SymbolBound (P : Family n → Prop) (d q K r : ℕ) : Prop :=
  ∃ D : Policy n, D.k = q ^ K ∧
    (∀ s, margin D.secret D.law.prob s = 1 / (D.k : ℝ)) ∧
    ∀ T : Family n, P T →
      (run D T).perfect (wins T) ∧
        ∀ v, Fintype.card ((run D T).Alphabet v) ≤ q ^ (d * K - r)

private theorem entropy_cap {A : Type} (D : FiniteScheme A) (p : A) {q w : ℕ}
    (hw : Fintype.card (D.Alphabet p) ≤ q ^ w) :
    D.shareEntropy p ≤ w * Real.log q := by
  apply (entropy_le_log_card (pushLaw (D.share p) D.law)).trans
  have hc : 0 < Fintype.card (D.Alphabet p) := by
    by_contra! h
    have : IsEmpty (D.Alphabet p) :=
      Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simpa using (pushLaw (D.share p) D.law).total
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hc) (by exact_mod_cast hw)

theorem SymbolBound.entropy (h : SymbolBound P d q K r) (hq : 2 ≤ q)
    (hk : 0 < K) (hr : r ≤ d*K) :
    ∃ D : Policy n, 0 < D.secretEntropy ∧ ∀ T, P T →
      (run D T).perfect (wins T) ∧
        ∀ v, (run D T).shareEntropy v ≤ (d - r / (K:ℝ)) * D.secretEntropy := by
  obtain ⟨D,size,mass,work⟩ := h
  have logpos := Real.log_pos (show (1:ℝ) < q by exact_mod_cast (show 1 < q by omega))
  have pos : 0 < D.k := by rw [size]; positivity
  have key : D.secretEntropy = K * Real.log q := by
    rw [FiniteScheme.secretEntropy,funext mass,entropy_uniform _ pos,size,Nat.cast_pow,Real.log_pow]
  refine ⟨D,by rw [key]; positivity,fun T ht ↦ ⟨(work T ht).1,fun v ↦ ?_⟩⟩
  apply (entropy_cap _ _ ((work T ht).2 v)).trans
  rw [key,←mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity),Nat.cast_sub hr,Nat.cast_mul]

end
end Hyper
