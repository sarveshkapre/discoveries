module

public import Nonregular
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

namespace CompositePartitions

/-- The span over the integers of all sections of an integer sequence in base k. -/
def integerKernelSpan (k : ℕ) (f : ℕ → ℤ) : Submodule ℤ (ℕ → ℤ) :=
  Submodule.span ℤ {g | ∃ l r : ℕ, r < k ^ l ∧ g = fun n => f (k ^ l * n + r)}

private def digitTwoShift : (ℕ → ℤ) →ₗ[ℤ] (ℕ → ℤ) where
  toFun g n := g (6 * n + 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem digitTwo_mem (f g : ℕ → ℤ) (hg : g ∈ integerKernelSpan 6 f) :
    digitTwoShift g ∈ integerKernelSpan 6 f := by
  have hle : integerKernelSpan 6 f ≤ (integerKernelSpan 6 f).comap digitTwoShift := by
    apply Submodule.span_le.mpr
    rintro k ⟨l, r, hr, rfl⟩
    apply Submodule.subset_span
    refine ⟨l + 1, 6 ^ l * 2 + r, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · funext n
      change f (6 ^ l * (6 * n + 2) + r) = f (6 ^ (l + 1) * n + (6 ^ l * 2 + r))
      congr 1
      rw [pow_succ]
      ring
  exact hle hg

private def evaluationDifference (x y : ℕ) : (ℕ → ℤ) →ₗ[ℤ] ZMod 2 where
  toFun g := (g x : ZMod 2) - (g y : ZMod 2)
  map_add' g h := by
    change ((g x + h x : ℤ) : ZMod 2) - ((g y + h y : ℤ) : ZMod 2) = _
    push_cast
    ring
  map_smul' c g := by
    change ((c * g x : ℤ) : ZMod 2) - ((c * g y : ℤ) : ZMod 2) = c • _
    rw [zsmul_eq_mul]
    push_cast
    ring

private theorem equalOnGenerators {s : Finset (ℕ → ℤ)} (x y : ℕ)
    (h : ∀ g : s, (g.val x : ZMod 2) = (g.val y : ZMod 2)) :
    ∀ g ∈ Submodule.span ℤ (s : Set (ℕ → ℤ)), (g x : ZMod 2) = (g y : ZMod 2) := by
  have hle : Submodule.span ℤ (s : Set (ℕ → ℤ)) ≤ (evaluationDifference x y).ker := by
    apply Submodule.span_le.mpr
    intro g hg
    exact sub_eq_zero.mpr (h ⟨g, hg⟩)
  intro g hg
  exact sub_eq_zero.mp (hle hg)

/-- A finitely generated base-six kernel has eventually periodic parity along
indices with 8u repeated twos. -/
theorem parity_periodic_of_finite_kernel (f : ℕ → ℤ) (h : (integerKernelSpan 6 f).FG) :
    ∃ P > 0, ∃ M : ℕ, ∀ u ≥ M,
      (f (repeatedTwo (8 * (u + P))) : ZMod 2) = (f (repeatedTwo (8 * u)) : ZMod 2) := by
  classical
  obtain ⟨s, hs⟩ := h
  let state (u : ℕ) (g : s) := (g.val (repeatedTwo (8 * u)) : ZMod 2)
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite state
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (by omega)
  let Agree (x y : ℕ) :=
    ∀ g ∈ integerKernelSpan 6 f, (g (repeatedTwo x) : ZMod 2) = (g (repeatedTwo y) : ZMod 2)
  have propagate (x y : ℕ) (hxy : Agree x y) : ∀ t : ℕ, Agree (x + t) (y + t) := by
    intro t
    induction t with
    | zero => simpa only [Nat.add_zero] using hxy
    | succ t ih =>
        intro g hg
        exact ih (digitTwoShift g) (digitTwo_mem f g hg)
  have habState : Agree (8 * a) (8 * b) := by
    dsimp only [Agree]
    rw [← hs]
    exact equalOnGenerators _ _ (congrFun heq)
  have hfmem : f ∈ integerKernelSpan 6 f := by
    apply Submodule.subset_span
    exact ⟨0, 0, by decide, by simp⟩
  refine ⟨b - a, by omega, a, fun u hu => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hu
  have h := (propagate _ _ habState (8 * t) f hfmem).symm
  rw [show a + t + (b - a) = b + t by omega, Nat.mul_add, Nat.mul_add]
  exact h

/-- Part (2) of Ulas–Żmija 6.8 at base six and parameter one, with regularity
expressed by finite generation of the integer kernel module. -/
theorem baseSixOne_valuation_not_regular :
    ¬ (integerKernelSpan 6 (fun n =>
      (padicValNat 6 (count 6 (Nat.le_add_right 2 4) 1 n) : ℤ))).FG := by
  intro hf
  obtain ⟨P, hP, M, hM⟩ := parity_periodic_of_finite_kernel _ hf
  apply repeated_valuation_parity_aperiodic
  refine ⟨P, hP, M, fun u hu => ?_⟩
  have h := hM u hu
  change ((repeatedValuation (u + P) : ℤ) : ZMod 2) =
      ((repeatedValuation u : ℤ) : ZMod 2) at h
  push_cast at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

end CompositePartitions
