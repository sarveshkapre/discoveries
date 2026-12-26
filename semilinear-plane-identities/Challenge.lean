module

public import Mathlib.Tactic

@[expose] public section

/-- Complementary wires implement a vector shift by selected powers of a map with three AND gates per bit per selector. -/
theorem PEqualNP.PlaneSharing.VariableShift :
    ∀ (n w : Nat) (f : Fin w → Fin w) (input : Fin w → Set (Fin n))
    (selectors : List (Set (Fin n) × Nat)) (base : Set (Set (Fin n))),
  let pair := fun (W : Set (Set (Fin n))) (a : Set (Fin n)) => a ∈ W ∧ aᶜ ∈ W
  (∀ j, pair base (input j)) → (∀ t ∈ selectors, pair base t.1) →
  ∃ V : Set (Set (Fin n)),
    (∀ P : Nat → Set (Set (Fin n)) → Prop, P 0 base →
      (∀ i W (a b : Set (Fin n)), P i W → pair W a → pair W b →
        P (i+1) (insert (a ∩ b) (insert (a ∩ b)ᶜ W))) →
      P (3*w*selectors.length) V) ∧
    ∀ j, pair V {x | x ∈ input ((f^[((selectors.map (fun t =>
      @ite Nat (x ∈ t.1) (Classical.propDecidable _) t.2 0)).sum)]) j)} := by
  sorry

/-- Nine additive slope maps meet the disjointness test and the displayed triangles witness the violation of the Desargues conclusion. -/
theorem PEqualNP.PlaneSharing.TwistedNine :
    let add := fun (x y : Nat) => (x%3 + y%3)%3 + 3*((x/3 + y/3)%3)
  let mul := fun (x y : Nat) => ((x%3)*(y%3) + 2*(x/3)*(y/3))%3 +
    3*(((x%3)*(y/3) + (x/3)*(y%3))%3)
  let conj := fun (x : Nat) => x%3 + 3*((2*(x/3))%3)
  let slope := fun (m x : Nat) => mul m (if mul m (conj m) = 2 then conj x else x)
  let inc := fun (p l : Nat) =>
    if 81 ≤ p then l == 90 || p-81 == l/9
    else if l = 90 then false
    else if l/9 = 9 then p/9 == l%9
    else p%9 == add (slope (l/9) (p/9)) (l%9)
  let col := fun (a b c : Nat) => ∃ l : Fin 91, inc a l.val ∧ inc b l.val ∧ inc c l.val
  (∀ m x y : Fin 9, slope m (add x y) = add (slope m x) (slope m y)) ∧
  (∀ m n x : Fin 9, m ≠ n → x ≠ 0 → slope m x ≠ slope n x) ∧
  col 0 9 18 ∧ col 0 10 20 ∧ col 0 1 3 ∧
  ¬ col 9 10 1 ∧ ¬ col 18 20 3 ∧
  col 9 10 90 ∧ col 18 20 90 ∧
  col 9 1 58 ∧ col 18 3 58 ∧
  col 10 1 28 ∧ col 20 3 28 ∧ ¬ col 90 58 28 := by
  sorry

/-- The stated trace shear is bijective and the transformed coefficients outside the two initial positions are nonzero. -/
theorem PEqualNP.PlaneSharing.DenseDifferences :
    ∀ (G K : Type) [Group G] [Fintype G] [DecidableEq G] [Field K]
    (act : G →* (K ≃+* K)) (i j : G) (m n u : K),
  let tr := fun z : K => ∑ g : G, act g z
  let a := fun x : K => m * act i x - n * act j x
  let s := fun y : K => y + u * tr y
  (∃ z, tr z ≠ 0) → tr u = 0 → u ≠ 0 → Function.Surjective a →
    Function.Bijective s ∧ ∃ v : K, v ≠ 0 ∧
      let coeff := fun g : G => (if g = i then m else 0) -
        (if g = j then n else 0) + u * act g v
      (∀ x, s (a x) = ∑ g : G, coeff g * act g x) ∧
      ∀ g, g ≠ i → g ≠ j → coeff g ≠ 0 := by
  sorry

/-- A key-preserving branch automorphism and sign choice followed by an automorphism and nonzero scaling give a permutation. -/
theorem PEqualNP.PlaneSharing.NormCoefficient :
    ∀ (K E : Type) [Field K] [Finite K] (key : K → E) (branch : E → K ≃+* K)
    (negative : E → Bool) (outer : K ≃+* K) (u : K), u ≠ 0 →
    (∀ z, key (-z) = key z) → (∀ e z, key (branch e z) = key z) →
    Function.Bijective (fun z : K =>
      u * outer (if negative (key z) then -(branch (key z) z) else branch (key z) z)) := by
  sorry
