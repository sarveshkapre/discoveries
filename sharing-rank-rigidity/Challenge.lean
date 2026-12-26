module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-- The rank is bounded by 3^k and loses at least two if the output differs from the displayed canonical flat form. -/
theorem PEqualNP.SharingRank.Rigidity :
    ∀ (m n : Nat),
      let R := Set (Fin m × Fin n)
      let B := Set (Fin m) × Set (Fin n)
      let T := B × Set Nat
      let raw := fun (q : T) => Set.prod q.1.1 q.1.2
      let run := fun (w : Nat → R) (q : T) => raw q ∩ {x | ∀ i, i ∈ q.2 → x ∈ w i}
      let cons := fun (g : T × T) (w : Nat → R) (i : Nat) =>
        Nat.casesOn i (run w g.1 ∪ run w g.2) w
      let stage := fun (g : T × T) (z : R) => (raw g.1 ∪ raw g.2) ∩ z
      ∀ (p : List (T × T)) (q : T),
        let z := run (p.foldr cons (fun _ => Set.univ)) q
        let h : Matrix (Fin m) (Fin n) ℝ := fun i j =>
          @ite ℝ ((i,j) ∈ z) (Classical.propDecidable _) 1 0
        h.rank ≤ 3 ^ p.length ∧
          (z ≠ raw q ∩ p.foldr stage Set.univ → h.rank + 2 ≤ 3 ^ p.length) := by
  sorry

/-- No clipped intersection of k two-rectangle unions represents the specified family for k at least three. -/
theorem PEqualNP.SharingRank.NoFlatFamily :
    ∀ (t : Nat),
  let W := BitVec 6 × (Fin t → Bool × Bool)
  let shared := fun (v : BitVec 6) => v.getLsbD 0 || v.getLsbD 1
  let base := fun (v : BitVec 6) => (v.getLsbD 2 || (v.getLsbD 3 && shared v)) &&
    (v.getLsbD 4 || (v.getLsbD 5 && shared v))
  let zero := fun (x y : W) => base (x.1 &&& y.1) = true ∧ ∀ i,
    ((x.2 i).1 && (y.2 i).1) = true ∨
      (((x.2 i).2 && (y.2 i).2) = true ∧ shared (x.1 &&& y.1) = true)
  ∀ (clipR clipC : Set W) (a b s u : Fin (t+3) → Set W),
    ¬ (∀ x y, zero x y ↔ x ∈ clipR ∧ y ∈ clipC ∧
      ∀ j, (x ∈ a j ∧ y ∈ s j) ∨ (x ∈ b j ∧ y ∈ u j)) := by
  sorry

/-- For each k at least three a square example has real rank 3^k minus two, optimal circuit cost k and optimal formula cost k+1. -/
theorem PEqualNP.SharingRank.ExactFamily :
    ∀ (t : Nat), ∃ n : Nat,
  let R := Set (Fin n × Fin n)
  let B := Set (Fin n) × Set (Fin n)
  let T := B × Set Nat
  let raw := fun (q : T) => Set.prod q.1.1 q.1.2
  let run := fun (w : Nat → R) (q : T) => raw q ∩ {x | ∀ i, i ∈ q.2 → x ∈ w i}
  let cons := fun (g : T × T) (w : Nat → R) (i : Nat) =>
    Nat.casesOn i (run w g.1 ∪ run w g.2) w
  let circuit := fun (j : Nat) (z : R) => ∃ (p : List (T × T)) (q : T),
    p.length = j ∧ run (p.foldr cons (fun _ => Set.univ)) q = z
  let formula := fun (j : Nat) (z : R) => ∀ P : Nat → R → Prop,
    (∀ (r c : Set (Fin n)), P 0 (Set.prod r c)) →
    (∀ i h a b, P i a → P h b → P (i+h) (a ∩ b)) →
    (∀ i h a b, P i a → P h b → P (i+h+1) (a ∪ b)) → P j z
  ∃ z : R,
    let h : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      @ite ℝ ((i,j) ∈ z) (Classical.propDecidable _) 1 0
    h.rank + 2 = 3^(t+3) ∧
    circuit (t+3) z ∧ (∀ j < t+3, ¬ circuit j z) ∧
    formula (t+4) z ∧ (∀ j < t+4, ¬ formula j z) := by
  sorry
