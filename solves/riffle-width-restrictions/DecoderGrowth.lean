import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

namespace RiffleGrowth

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Dimension growth under a span-preserving expansion is submodular. -/
theorem expansion_submodular (E : Submodule K V → Submodule K V) (mono : Monotone E)
    (join : ∀ X Y, E (X ⊔ Y) = E X ⊔ E Y) (X Y : Submodule K V) :
    Module.finrank K (E (X ⊔ Y)) + Module.finrank K (E (X ⊓ Y)) ≤
    Module.finrank K (E X) + Module.finrank K (E Y) := by
  rw [join, ← Submodule.finrank_sup_add_finrank_inf_eq (E X) (E Y)]
  exact Nat.add_le_add_left (Submodule.finrank_mono
    (le_inf (mono inf_le_left) (mono inf_le_right))) _

/-- A union of translates of a minimal-expansion space has nonpositive
deficit. The hypotheses on each translate are exactly the minimum-ratio
property transported by an invertible map commuting with the expansion. -/
theorem join_deficit {L : Type*} [Lattice L] [OrderBot L]
    (f : L → ℚ) (submod : ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y)
    (zero : f ⊥ = 0) (pieces : List L)
    (piece_zero : ∀ W ∈ pieces, f W = 0)
    (minimal : ∀ W ∈ pieces, ∀ X ≤ W, 0 ≤ f X) :
    f (pieces.foldr (· ⊔ ·) ⊥) ≤ 0 := by
  induction pieces with
  | nil => simp [zero]
  | cons W tail ih =>
    have ht := ih (fun X hx => piece_zero X (List.mem_cons_of_mem W hx))
      (fun X hx => minimal X (List.mem_cons_of_mem W hx))
    let A := tail.foldr (· ⊔ ·) ⊥
    have hw := piece_zero W (List.mem_cons_self ..)
    have hi := minimal W (List.mem_cons_self ..) (W ⊓ A) inf_le_left
    have h := submod W A
    change f A ≤ 0 at ht
    change f (W ⊔ A) ≤ 0
    linarith

#print axioms expansion_submodular
#print axioms join_deficit

private def joinList {L : Type*} [Lattice L] [OrderBot L] (pieces : List L) : L :=
  pieces.foldr (· ⊔ ·) ⊥

private theorem join_append {L : Type*} [Lattice L] [OrderBot L] (xs ys : List L) :
    joinList (xs ++ ys) = joinList xs ⊔ joinList ys := by
  induction xs with
  | nil => simp [joinList]
  | cons x xs ih =>
    change x ⊔ joinList (xs ++ ys) = (x ⊔ joinList xs) ⊔ joinList ys
    rw [ih, sup_assoc]

/-- Linear Plünnecke iteration in its submodular form. E expands a space by
the given order automorphisms. A minimum-ratio seed gives a bound on every
iterate when its dimension deficit is invariant under the automorphisms. -/
theorem iterated_growth {L : Type*} [Lattice L] [OrderBot L]
    (T : List (L ≃o L)) (E : L → L) (size : L → ℚ) (k : ℚ) (hk : 0 ≤ k)
    (images : ∀ W, E W = (T.map (fun g => g W)).foldr (· ⊔ ·) ⊥)
    (ebot : E ⊥ = ⊥) (esup : ∀ W Y, E (W ⊔ Y) = E W ⊔ E Y)
    (f : L → ℚ) (deficit : ∀ W, f W = size (E W) - k * size W) (fbot : f ⊥ = 0)
    (submod : ∀ W Y, f (W ⊔ Y) + f (W ⊓ Y) ≤ f W + f Y)
    (invariant : ∀ g ∈ T, ∀ W, f (g W) = f W)
    (X : L) (tight : f X = 0) (minimal : ∀ W ≤ X, 0 ≤ f W) (t : ℕ) :
    size (E^[t] X) ≤ k^t * size X := by
  let good := fun W : L => f W = 0 ∧ ∀ Y ≤ W, 0 ≤ f Y
  have stable (g : L ≃o L) (hg : g ∈ T) (W : L) (hw : good W) : good (g W) := by
    refine ⟨(invariant g hg W).trans hw.1, ?_⟩
    intro Y hy
    have hle : g.symm Y ≤ W := by simpa using g.symm.monotone hy
    have hv := hw.2 (g.symm Y) hle
    have hval : f Y = f (g.symm Y) := by simpa using invariant g hg (g.symm Y)
    rw [hval]
    exact hv
  have expand (xs : List L) :
      E (joinList xs) = joinList (xs.flatMap fun W => T.map fun g => g W) := by
    induction xs with
    | nil => simpa [joinList] using ebot
    | cons W ws ih =>
      simp only [List.flatMap_cons, join_append]
      change E (W ⊔ joinList ws) = joinList (T.map (fun g => g W)) ⊔ _
      rw [esup, ih, images W]
      rfl
  have copies (i : ℕ) : ∃ xs : List L, E^[i] X = joinList xs ∧ ∀ W ∈ xs, good W := by
    induction i with
    | zero =>
      exact ⟨[X], by simp [joinList], by simpa using And.intro tight minimal⟩
    | succ i ih =>
      obtain ⟨xs, hx, hgood⟩ := ih
      refine ⟨xs.flatMap (fun W => T.map fun g => g W), ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hx, expand]
      · intro W hw
        obtain ⟨Y, hy, hz⟩ := List.mem_flatMap.mp hw
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
        exact stable g hg Y (hgood Y hy)
  induction t with
  | zero => simp
  | succ i ih =>
    obtain ⟨xs, hx, hgood⟩ := copies i
    have hf := join_deficit f submod fbot xs (fun W h => (hgood W h).1)
      (fun W h => (hgood W h).2)
    change f (joinList xs) ≤ 0 at hf
    rw [← hx, deficit] at hf
    rw [Function.iterate_succ_apply', pow_succ']
    calc
      _ ≤ k * size (E^[i] X) := sub_nonpos.mp hf
      _ ≤ k * (k^i * size X) := mul_le_mul_of_nonneg_left ih hk
      _ = _ := (mul_assoc ..).symm

#print axioms iterated_growth

end RiffleGrowth
