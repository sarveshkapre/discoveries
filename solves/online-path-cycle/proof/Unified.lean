import Views

/-!
# Restricting the cycle dealer to a path

The sixth arrival leaves a path. Deleting the last vertex preserves the first six reports,
so the path dealer can issue exactly the shares that the cycle dealer would issue.
The key identity is `Unified.run_eq`. It holds for every policy, before any cost bound is used.
-/

namespace Unified

open CsirmazAudit

theorem compose {X Y Z : Type} (D : FiniteScheme Z) (f : Y → Z) (g : X → Y) :
    pull (pull D f) g = pull D (f ∘ g) := rfl

/-- Re-encoding the visible history before dealing gives the same six shares as restricting
the completed run. The address maps agree by `earlier`. -/
theorem run_eq (D : Seven.Policy) {p : List ℕ} (hp : Six.valid p) :
    Six.run (pull D widen) p = pull (Seven.run D p) keep := by
  calc
    Six.run (pull D widen) p = pull D (widen ∘ Six.addr p) := compose D widen (Six.addr p)
    _ = pull D (Seven.addr p ∘ keep) := congrArg (pull D) (earlier hp)
    _ = pull (Seven.run D p) keep := (compose D (Seven.addr p) keep).symm

/-- The given cycle policy is perfect and meets the cost bound in every arrival order. -/
def handles (D : Seven.Policy) (t : ℝ) :=
  ∀ p, Seven.valid p → (Seven.run D p).perfect Seven.auth ∧
    ∀ i, (Seven.run D p).shareEntropy i ≤ t * D.secretEntropy

/-- The corresponding guarantee for a fixed path policy. -/
def firstSix (D : Six.Policy) (t : ℝ) :=
  ∀ p, Six.valid p → (Six.run D p).perfect Six.auth ∧
    ∀ i, (Six.run D p).shareEntropy i ≤ t * D.secretEntropy

theorem share_pull {X Y : Type} (D : FiniteScheme Y) (f : X → Y) (i : X) :
    (pull D f).shareEntropy i = D.shareEntropy (f i) := rfl

theorem secret_pull {X Y : Type} (D : FiniteScheme Y) (f : X → Y) :
    (pull D f).secretEntropy = D.secretEntropy := rfl

/-- Deleting the final vertex preserves perfection and the entropy bound on each share. -/
theorem restricted (R : FiniteScheme Six.V) (C : FiniteScheme Seven.V)
    (cap : ℝ) (eq : R = pull C keep)
    (g : C.perfect Seven.auth ∧ ∀ i, C.shareEntropy i ≤ cap) :
    R.perfect Six.auth ∧ ∀ i, R.shareEntropy i ≤ cap := by
  subst R
  obtain ⟨hPerfect, hBound⟩ := g
  exact ⟨restrictPerfect C hPerfect, fun i => hBound (keep i)⟩

/-- The path policy uses the cycle policy on the same visible history in every order. -/
theorem restrict_policy {D : Seven.Policy} {b : ℝ} (h : handles D b) :
    firstSix (pull D widen) b := by
  intro p hp
  rw [secret_pull]
  exact restricted _ _ (b * D.secretEntropy) (run_eq D hp) (h p hp)

/-- Every feasible cycle cost is feasible on the path, with the same secret distribution. -/
theorem deletion {b : ℝ} (h : Seven.feasible b) : Six.feasible b := by
  obtain ⟨D, hPositive, hPolicy⟩ := h
  refine ⟨pull D widen, ?_, restrict_policy (D := D) (b := b) hPolicy⟩
  rw [secret_pull]
  exact hPositive

theorem path_minimum : IsLeast {t : ℝ | Six.feasible t} (7 / 4) :=
  ⟨deletion Seven.optimal.1, fun t ht => Six.lower t ht⟩

/-- Both infima equal the cost attained by the cycle dealer and its restriction. -/
theorem exact_values : Six.complexity = 7 / 4 ∧ Seven.complexity = 7 / 4 :=
  ⟨path_minimum.csInf_eq, Seven.exact_complexity⟩

end Unified
