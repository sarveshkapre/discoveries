import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

namespace RiffleKernel

variable {F E V : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup V] [Module F V] {n r s m u : ℕ}

/-- In coordinates at a root, S shifts a vector polynomial one place to
the right, discarding its constant term, and c reads the constant term.
The kernel has zero constant term. A shifted member stays in the kernel
as soon as its new constant term passes the rows at this root. -/
theorem root_detection
    (A : E →ₗ[F] (Fin r → F)) (S : E →ₗ[F] E) (c : E →ₗ[F] V)
    (rows : V →ₗ[F] (Fin m → F))
    (coeff : ∀ x, (∀ j : ℕ, c (S^[j] x) = 0) → x = 0)
    (root : ∀ x, A x = 0 → c x = 0)
    (divide : ∀ x, A x = 0 → rows (c (S x)) = 0 → A (S x) = 0)
    (x : E) (hx : A x = 0)
    (invisible : ∀ j : ℕ, rows (c (S^[j] x)) = 0) : x = 0 := by
  have stays (j : ℕ) : A (S^[j] x) = 0 := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact divide _ ih (by simpa only [Function.iterate_succ_apply'] using invisible (j+1))
  exact coeff x fun j => root _ (stays j)

#print axioms root_detection

/-- A repeated factor would permit division once for every member.
Under coefficient detection this forces the entire kernel to be zero. -/
theorem no_double_root (A : E →ₗ[F] (Fin r → F))
    (S : E →ₗ[F] E) (c : E →ₗ[F] V)
    (coeff : ∀ x, (∀ j : ℕ, c (S^[j] x) = 0) → x = 0)
    (root : ∀ x, A x = 0 → c x = 0)
    (divide : ∀ x, A x = 0 → A (S x) = 0) :
    Function.Injective A := by
  intro x y eq
  apply sub_eq_zero.mp
  exact root_detection A S c (0 : V →ₗ[F] (Fin 0 → F)) coeff root
    (fun z h _ => divide z h) _ (by rw [map_sub, eq, sub_self]) (fun _ => rfl)

#print axioms no_double_root

/-- The trace uses m rows on each of u coefficient vectors after removing
the common factor. Here d = n-s and u = n-2s+1. The divisibility and
the interpretation of the trace are established in the written proof. -/
theorem heavy_multiplicity [FiniteDimensional F E]
    (A : E →ₗ[F] (Fin r → F)) (S : E →ₗ[F] E) (c : E →ₗ[F] V)
    (rows : V →ₗ[F] (Fin m → F))
    (coeff : ∀ x, (∀ j : ℕ, c (S^[j] x) = 0) → x = 0)
    (root : ∀ x, A x = 0 → c x = 0)
    (divide : ∀ x, A x = 0 → rows (c (S x)) = 0 → A (S x) = 0)
    (traceMap : LinearMap.ker A →ₗ[F] (Fin u → Fin m → F))
    (trace_zero : ∀ x, traceMap x = 0 → ∀ j : ℕ, rows (c (S^[j] x.val)) = 0)
    (size : 2 * Module.finrank F E = n * (n + 1) + u * n)
    (narrow : 2 * r < n * (n + 1)) : n < 2 * m := by
  have det : Function.Injective traceMap := by
    intro x y h
    apply sub_eq_zero.mp
    apply Subtype.ext
    exact root_detection A S c rows coeff root divide (x-y).val (x-y).property
      (trace_zero (x-y) (by rw [map_sub, h, sub_self]))
  have cap : Module.finrank F (LinearMap.ker A) ≤ u * m := by
    simpa [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_injective det
  have img : Module.finrank F (LinearMap.range A) ≤ r := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      Submodule.finrank_le (LinearMap.range A)
  by_contra! h
  have scaled := Nat.mul_le_mul_left u h
  nlinarith [A.finrank_range_add_finrank_ker]

#print axioms heavy_multiplicity
end RiffleKernel
