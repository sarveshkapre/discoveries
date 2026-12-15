import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RiffleDictionary

variable {F E V Y : Type*} [Field F]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y]

/-- If a readout detects the initial block and kills the later translates,
    an injective shift makes all blocks independent of each other. -/
theorem blocks_injective (T : E →ₗ[F] E) (C : E →ₗ[F] Y)
    (B : ℕ → V →ₗ[F] E) (shift : ∀ j v, T (B j v) = B (j+1) v)
    (hinj : Function.Injective T) (detect : Function.Injective (C.comp (B 0)))
    (m : ℕ) (kill : ∀ j, 0 < j → j < m → ∀ v, C (B j v) = 0)
    (u : Fin m → V) (hz : ∑ i : Fin m, B i (u i) = 0) : ∀ i, u i = 0 := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hz
    have hread := congrArg C hz
    rw [map_add, map_sum, map_zero] at hread
    have htail : ∀ i : Fin m, C (B i.succ (u i.succ)) = 0 := fun i =>
      kill i.succ (Nat.zero_lt_succ _) i.succ.isLt _
    simp_rw [htail] at hread
    have hfirst : u 0 = 0 := by
      apply detect
      simpa using hread
    rw [hfirst, map_zero, zero_add] at hz
    have subzero : ∑ i : Fin m, B i (u i.succ) = 0 := by
      apply hinj
      rw [map_sum, map_zero]
      simpa only [shift, Fin.val_succ] using hz
    intro i
    refine Fin.cases hfirst (fun j => ?_) i
    exact ih (fun j hj hjm => kill j hj (Nat.lt_succ_of_lt hjm))
      (fun j => u j.succ) subzero j

#print axioms blocks_injective

/-- A translate of a dot-product level distinguishes its own symbol on a
    common rational sphere. This is the support step in the direct construction. -/
theorem shell_separates {d : ℕ} (a b t u : Fin d → ℚ)
    (shell : ∑ i, a i ^ 2 = ∑ i, b i ^ 2)
    (layer : ∑ i, b i * t i = ∑ i, b i * u i)
    (collision : ∀ i, a i + t i = b i + u i) : a = b ∧ t = u := by
  have coord : ∀ i, (a i - b i)^2 =
      a i ^ 2 - b i ^ 2 + 2 * (b i * t i - b i * u i) := by
    intro i
    have hi : u i = a i + t i - b i := by linarith [collision i]
    rw [hi]
    ring
  have total : ∑ i, (a i - b i)^2 = 0 := by
    simp_rw [coord]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, shell, layer]
    ring
  have each := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => sq_nonneg (a i - b i))).mp total
  have eq : a = b := by
    funext i
    have hi := each i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  refine ⟨eq, ?_⟩
  funext i
  simpa only [eq, add_right_inj] using collision i

#print axioms shell_separates
end RiffleDictionary
