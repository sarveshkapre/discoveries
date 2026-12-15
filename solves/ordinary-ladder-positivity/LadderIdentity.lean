import Mathlib

namespace OrdinaryLadder

open Finset

abbrev PairColor (α : Type*) [LT α] := {p : α × α // p.1 < p.2}

variable {α : Type*} [LinearOrder α]

def rail (p : PairColor α) (b : Bool) : α × α := if b then p.val.swap else p.val

theorem rail_distinct (p : PairColor α) (b : Bool) : (rail p b).1 ≠ (rail p b).2 := by
  cases b
  · exact p.property.ne
  · exact p.property.ne.symm

def pairDisjoint (p q : PairColor α) : Prop :=
  p.val.1 ≠ q.val.1 ∧ p.val.1 ≠ q.val.2 ∧ p.val.2 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2

instance (p q : PairColor α) : Decidable (pairDisjoint p q) := by unfold pairDisjoint; infer_instance

def allowed (p q : PairColor α) (b c : Bool) : Prop :=
  (rail p b).1 ≠ (rail q c).1 ∧ (rail p b).2 ≠ (rail q c).2

instance (p q : PairColor α) (b c : Bool) : Decidable (allowed p q b c) := by unfold allowed; infer_instance

theorem at_least_one (p q : PairColor α) (b : Bool) :
    allowed p q b false ∨ allowed p q b true := by
  have hp := rail_distinct p b
  have hq := q.property.ne
  by_contra h
  have h₁ : (rail p b).1 = q.val.1 ∨ (rail p b).2 = q.val.2 := by
    by_cases ha : (rail p b).1 = q.val.1
    · exact Or.inl ha
    by_cases hb : (rail p b).2 = q.val.2
    · exact Or.inr hb
    · exact (h (Or.inl ⟨ha,hb⟩)).elim
  have h₂ : (rail p b).1 = q.val.2 ∨ (rail p b).2 = q.val.1 := by
    by_cases ha : (rail p b).1 = q.val.2
    · exact Or.inl ha
    by_cases hb : (rail p b).2 = q.val.1
    · exact Or.inr hb
    · exact (h (Or.inr ⟨ha,hb⟩)).elim
  rcases h₁ with ha | ha <;> rcases h₂ with hb | hb
  · exact hq (ha.symm.trans hb)
  · exact hp (ha.trans hb.symm)
  · exact hp (hb.trans ha.symm)
  · exact hq (hb.symm.trans ha)

theorem both_iff (p q : PairColor α) (b : Bool) :
    (allowed p q b false ∧ allowed p q b true) ↔ pairDisjoint p q := by
  cases b <;> dsimp [allowed, rail, pairDisjoint] <;> tauto

variable {R : Type*} [CommSemiring R]

theorem orientations_weight (p q : PairColor α) (b : Bool) (x : R) :
    (∑ c : Bool, if allowed p q b c then x else 0) =
      (1 + if pairDisjoint p q then 1 else 0) * x := by
  rw [Fintype.sum_bool]
  have h₁ := at_least_one p q b
  have h₂ := both_iff p q b
  split_ifs <;> simp_all [add_mul, one_mul]

variable [Fintype α]

def orderedTail (w : PairColor α → R) : ℕ → PairColor α → Bool → R
  | 0, _, _ => 1
  | n+1, p, b => ∑ q : PairColor α, w q * ∑ c : Bool,
      if allowed p q b c then orderedTail w n q c else 0

def kernelTail (D : PairColor α → PairColor α → R) (w : PairColor α → R) : ℕ → PairColor α → R
  | 0, _ => 1
  | n+1, p => ∑ q : PairColor α, w q * D p q * kernelTail D w n q

def disjointKernel (p q : PairColor α) : R := if pairDisjoint p q then 1 else 0

def ladderKernel (p q : PairColor α) : R := 1 + disjointKernel p q

theorem orderedTail_eq (w : PairColor α → R) (n : ℕ) (p : PairColor α) (b : Bool) :
    orderedTail w n p b = kernelTail ladderKernel w n p := by
  induction n generalizing p b with
  | zero => rfl
  | succ n ih =>
      simp only [orderedTail, kernelTail, ih]
      apply sum_congr rfl
      intro q _
      rw [orientations_weight]
      rw [ladderKernel, disjointKernel, mul_assoc]

def ladderColoringSum (w : PairColor α → R) (n : ℕ) : R :=
  ∑ p : PairColor α, w p * ∑ b : Bool, orderedTail w n p b

def chainSum (D : PairColor α → PairColor α → R) (w : PairColor α → R) (n : ℕ) : R :=
  ∑ p : PairColor α, w p * kernelTail D w n p

theorem ladderColoringSum_eq (w : PairColor α → R) (n : ℕ) :
    ladderColoringSum w n = 2 * chainSum ladderKernel w n := by
  rw [ladderColoringSum, chainSum, mul_sum]
  apply sum_congr rfl
  intro p _
  simp [orderedTail_eq, two_mul, mul_add]

def addUnitKernel (D : PairColor α → PairColor α → R) (p q : PairColor α) : R := 1 + D p q

theorem kernelTail_split (D : PairColor α → PairColor α → R) (w : PairColor α → R)
    (n : ℕ) (p : PairColor α) :
    kernelTail (addUnitKernel D) w n p = kernelTail D w n p +
      ∑ i ∈ range n, (kernelTail D w i p * chainSum (addUnitKernel D) w (n-1-i)) := by
  induction n generalizing p with
  | zero => simp [kernelTail]
  | succ n ih =>
      have hswap :
          (∑ q : PairColor α, w q * D p q *
            ∑ i ∈ range n, (kernelTail D w i q * chainSum (addUnitKernel D) w (n-1-i))) =
          ∑ i ∈ range n, (kernelTail D w (i+1) p * chainSum (addUnitKernel D) w (n-1-i)) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        simp only [kernelTail, sum_mul, mul_assoc]
      calc
        kernelTail (addUnitKernel D) w (n+1) p =
            chainSum (addUnitKernel D) w n +
              ∑ q : PairColor α, w q * D p q * kernelTail (addUnitKernel D) w n q := by
          simp [kernelTail, addUnitKernel, chainSum, mul_add, add_mul, sum_add_distrib]
        _ = chainSum (addUnitKernel D) w n + (kernelTail D w (n+1) p +
              ∑ i ∈ range n, (kernelTail D w (i+1) p * chainSum (addUnitKernel D) w (n-1-i))) := by
          simp_rw [ih, mul_add, sum_add_distrib, hswap]
          congr 1
        _ = kernelTail D w (n+1) p +
              ∑ i ∈ range (n+1), (kernelTail D w i p * chainSum (addUnitKernel D) w (n+1-1-i)) := by
          rw [sum_range_succ']
          simp only [Nat.add_sub_cancel, Nat.sub_zero]
          have hs : (∑ i ∈ range n, kernelTail D w (i+1) p * chainSum (addUnitKernel D) w (n-(i+1))) =
              ∑ i ∈ range n, kernelTail D w (i+1) p * chainSum (addUnitKernel D) w (n-1-i) := by
            apply sum_congr rfl
            intro i _
            rw [show n-(i+1) = n-1-i by omega]
          rw [hs]
          simp only [kernelTail, one_mul]
          ac_rfl

theorem chainSum_first_cut (D : PairColor α → PairColor α → R) (w : PairColor α → R) (n : ℕ) :
    chainSum (addUnitKernel D) w n = chainSum D w n +
      ∑ i ∈ range n, (chainSum D w i * chainSum (addUnitKernel D) w (n-1-i)) := by
  calc
    _ = ∑ p : PairColor α, w p * (kernelTail D w n p +
        ∑ i ∈ range n, (kernelTail D w i p * chainSum (addUnitKernel D) w (n-1-i))) := by
      unfold chainSum
      apply sum_congr rfl
      intro p _
      rw [kernelTail_split]
      rfl
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      rw [sum_comm]
      simp only [chainSum, sum_mul, mul_assoc]

theorem chain_closed (S : Subsemiring R) (D : PairColor α → PairColor α → R)
    (w : PairColor α → R) (h : ∀ n, chainSum D w n ∈ S) (n : ℕ) :
    chainSum (addUnitKernel D) w n ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [chainSum_first_cut]
      refine S.add_mem (h n) (S.sum_mem ?_)
      intro i hi
      exact S.mul_mem (h i) (ih (n-1-i) (by have := mem_range.mp hi; omega))

theorem ladder_closed_of_blowups (S : Subsemiring R) (w : PairColor α → R)
    (h : ∀ n, chainSum disjointKernel w n ∈ S) (n : ℕ) : ladderColoringSum w n ∈ S := by
  rw [ladderColoringSum_eq]
  exact S.mul_mem (ofNat_mem S 2) (chain_closed S disjointKernel w h n)

#print axioms ladderColoringSum_eq
#print axioms chainSum_first_cut
#print axioms ladder_closed_of_blowups

end OrdinaryLadder
