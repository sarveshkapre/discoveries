import Sharing.Path.Telescope
import Sharing.Path.Restriction

/-! # Lower bounds for paths and cycles

The reusable statement is `block_bound`. The parameter m counts isolated
vertices in an *induced* copy of a four-vertex path plus those vertices.
-/
namespace Arrival
open Finset
noncomputable section

/-- A four-path with m isolates forces the ratio (4m+3)/(2m+2). -/
def barrier (m : ℕ) : ℝ := 2 - 1 / (2 * (m : ℝ) + 2)

/-- The cost bound holds for each feasible dealer, regardless of linearity. -/
theorem price {D : Policy} {G : Graph} {m n : ℕ} {t : ℝ}
    (h : achieves D G n t) (fit : Fits G n (block m) (m+4)) :
    barrier m ≤ t := by
  have left := telescope h fit (p := m) (r := m+1) (Or.inl ⟨rfl,rfl⟩) (le_refl m)
  have right := telescope h fit (p := m+1) (r := m) (Or.inr ⟨rfl,rfl⟩) (le_refl m)
  have join := diminish D (block m) m (range m) (insert (m+1) (range m))
    (subset_insert _ _) (by simp)
  have need := core (h.laws fit)
  have raw : 3 ≤ 2 * (t - (m : ℝ) * (2-t)) := by
    apply le_of_mul_le_mul_right _ h.1
    linarith only [left,right,join,need]
  unfold barrier
  rw [sub_le_comm, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * m + 2)]
  linarith only [raw]

/-- An obstruction that transfers to any graph containing the block. -/
theorem block_bound {G : Graph} {m n : ℕ} (fit : Fits G n (block m) (m+4)) :
    (barrier m : EReal) ≤ complexity G n := by
  unfold complexity
  refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
  obtain ⟨D,h⟩ := ht
  exact EReal.coe_le_coe_iff.mpr (price h fit)

/-- One bound for every n ≥ 4, using the largest supported number of isolates. -/
theorem path_cycle_bound (n : ℕ) (hn : 4 ≤ n) :
    (barrier ((n-4)/2) : EReal) ≤ complexity path n ∧
    complexity path n ≤ complexity (cycle (n+1)) (n+1) :=
  ⟨block_bound (block_in_path (by omega)), path_le_cycle n⟩

theorem even_bound (n : ℕ) (hn : 4 ≤ n) (parity : n % 2 = 0) :
    ((2 - 1 / ((n : ℝ) - 2) : ℝ) : EReal) ≤ complexity path n ∧
    complexity path n ≤ complexity (cycle (n+1)) (n+1) := by
  have h := path_cycle_bound n hn
  have eq : 2 * (((n-4)/2 : ℕ) : ℝ) + 2 = (n : ℝ) - 2 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show 2*((n-4)/2)+2+2 = n by omega)
  unfold barrier at h
  rwa [eq] at h

theorem odd_bound (n : ℕ) (hn : 5 ≤ n) (parity : n % 2 = 1) :
    ((2 - 1 / ((n : ℝ) - 3) : ℝ) : EReal) ≤ complexity path n ∧
    complexity path n ≤ complexity (cycle (n+1)) (n+1) := by
  have h := path_cycle_bound n (by omega)
  have eq : 2 * (((n-4)/2 : ℕ) : ℝ) + 2 = (n : ℝ) - 3 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show 2*((n-4)/2)+2+3 = n by omega)
  unfold barrier at h
  rwa [eq] at h

end
end Arrival
