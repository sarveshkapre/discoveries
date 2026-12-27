import Growth.Discount
import Growth.Span
import Mathlib.Data.Fintype.BigOperators

/-!
# Summing over starting vertices

An address starts at one of two initial individuals and follows a
list of child ranks. Bound the ranks and the free depths by the same
arbitrary cutoff. With one specified depth the geometric discount in
that depth survives the search over all the other coordinates.
-/

noncomputable section
open Finset Real
namespace PA.BirthRate

/-- The seed side and d ranks. Rank zero selects the first child. -/
abbrev Path (m d : ℕ) := Fin 2 × (Fin d → Fin m)

/-- A starting point with arbitrary depth below the cutoff. -/
abbrev Vertex (m : ℕ) := Σ d : Fin m, Path m d

/-- The first of k+1 hosts has a specified depth d. -/
abbrev Roots (k m d : ℕ) := Path m d × (Fin k → Vertex m)

variable (f : BirthRate) {k m d : ℕ} {s : ℝ}

/-- The Laplace transform along a sequence of independent births. -/
def weight (s : ℝ) (v : Fin d → Fin m) : ℝ :=
  ∏ i, f.birth s ((v i : ℕ)+1)

def vertexWeight (s : ℝ) (u : Vertex m) : ℝ := f.weight s u.2.2

def rootsWeight (s : ℝ) (z : Roots k m d) : ℝ :=
  f.weight s z.1.2 * ∏ j, f.vertexWeight s (z.2 j)

theorem weight_pos (hs : f.b < s) (v : Fin d → Fin m) :
    0 < f.weight s v := prod_pos fun _ _ => f.birth_pos hs _

/-- The same product sum prices the first child tuple across d hosts
and a chain of d births in one host. -/
theorem weights_le (hs : f.b < s) (m d : ℕ) :
    ∑ v : Fin d → Fin m, f.weight s v ≤ f.price s ^ d := by
  have step : (∑ i : Fin m, f.birth s ((i:ℕ)+1)) ≤ f.price s := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f.birth s (i+1))]
    exact f.sum_birth_le hs m
  have eq := Fintype.prod_sum fun (_ : Fin d) (i : Fin m) => f.birth s ((i:ℕ)+1)
  unfold weight
  rw [← eq, prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (f.birth_pos hs _).le) step d

theorem path_le (hs : f.b < s) (m d : ℕ) :
    ∑ x : Path m d, f.weight s x.2 ≤ 2 * f.price s ^ d := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (f.weights_le hs m d) (by norm_num)

theorem vertices_le (hs : f.b < s) (small : f.price s < 1) (m : ℕ) :
    ∑ v : Vertex m, f.vertexWeight s v ≤ 2 * (1-f.price s)⁻¹ := by
  rw [Fintype.sum_sigma]
  apply le_trans (b := ∑ i : Fin m, 2 * f.price s ^ (i:ℕ))
    (sum_le_sum fun i _ => f.path_le hs m i)
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => f.price s ^ i)]
  exact mul_le_mul_of_nonneg_left (Growth.geom_le (f.price_pos hs).le small m) (by norm_num)

/-- Uniform finite bound for all tuples of starting vertices. -/
theorem roots_le (hs : f.b < s) (small : f.price s < 1) (k m d : ℕ) :
    ∑ z : Roots k m d, f.rootsWeight s z ≤
      (2 * (1 - f.price s)⁻¹)^k * 2 * f.price s ^ d := by
  have hv : 0 ≤ ∑ v : Vertex m, f.vertexWeight s v :=
    sum_nonneg fun v _ => (f.weight_pos hs v.2.2).le
  have h := pow_le_pow_left₀ hv (f.vertices_le hs small m) k
  have eq := Fintype.prod_sum fun (_ : Fin k) (v : Vertex m) => f.vertexWeight s v
  rw [prod_const, card_univ, Fintype.card_fin] at eq
  have h0 := f.price_pos hs
  rw [Fintype.sum_prod_type]
  simp only [rootsWeight, ← mul_sum, ← eq, ← sum_mul]
  rw [mul_comm, mul_assoc _ 2]
  exact mul_le_mul h (f.path_le hs m d)
    (sum_nonneg fun v _ => (f.weight_pos hs v.2).le)
    (pow_nonneg (hv.trans (f.vertices_le hs small m)) k)

end PA.BirthRate
