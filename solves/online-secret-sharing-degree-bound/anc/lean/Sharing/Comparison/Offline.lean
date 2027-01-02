import Sharing.Comparison.OfflineLaw
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-! # A rank-independent offline degree bound -/
namespace Offline
open Hyper Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {n d : ℕ} {T : Family n} {e : Edge n} {v : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}

/-- The scheme is chosen with the family known. The cost is local to the participant. -/
theorem local_bound (T : Family n) (he : ∀ e ∈ T, e.Nonempty) :
    ∃ D : FiniteScheme (Fin n), 0 < D.secretEntropy ∧ D.perfect (wins T) ∧
      ∀ v, D.shareEntropy v ≤ ((#(incident T v):ℝ)+1)/2 * D.secretEntropy := by
  obtain ⟨p,h,pr⟩ := Nat.exists_infinite_primes (n+1)
  let : Fact p.Prime := ⟨pr⟩
  let a : Fin n → ZMod p := fun i ↦ (i.val : ZMod p)
  have hin : Function.Injective a := by
    intro i j hi
    apply Fin.ext
    have w := congrArg ZMod.val hi
    unfold a at w
    rwa [ZMod.val_natCast_of_lt (show i.val < p by omega),
      ZMod.val_natCast_of_lt (show j.val < p by omega)] at w
  exact ⟨scheme hin he,positive hin he,correct hin he, cap hin he⟩

theorem degree (g : Valid T d) :
    ∃ D : FiniteScheme (Fin n), 0 < D.secretEntropy ∧ D.perfect (wins T) ∧
      ∀ v, D.shareEntropy v ≤ ((d:ℝ)+1)/2 * D.secretEntropy := by
  obtain ⟨D,h,p,c⟩ := local_bound T g.exists_mem
  refine ⟨D,h,p,?_⟩
  intro v
  apply (c v).trans
  apply mul_le_mul_of_nonneg_right _ h.le
  have dv : (#(incident T v):ℝ) ≤ d := by exact_mod_cast g.degree v
  linarith

end
end Offline
