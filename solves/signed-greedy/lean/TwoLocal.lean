import Residue

/-!
In a step-two progression window every mark has the missing parity.
For at most four earlier coefficients the parity equations of five
consecutive blocks force two overlapping triples of choices to contain
exactly one point of that parity. The three intervening gaps then sum to four.
-/

open Finset
namespace SignedGreedy

private def padded (r : Rule) (j : ℕ) : ℤ := if j < r.h then r.c j else 0

private theorem dot_parity (r : Rule) (hw : r.h ≤ 4) (x : ℕ → ℤ) :
    (∑ j ∈ range r.h, r.c j * x j) % 2 =
      (padded r 0 % 2 * (x 0 % 2) + padded r 1 % 2 * (x 1 % 2) +
       padded r 2 % 2 * (x 2 % 2) + padded r 3 % 2 * (x 3 % 2)) % 2 := by
  have pad : (∑ j ∈ range r.h, r.c j * x j) =
      ∑ j ∈ range 4, padded r j * x j := by
    calc
      _ = ∑ j ∈ range r.h, padded r j * x j := by
        apply sum_congr rfl
        intro j hj
        rw [padded, if_pos (mem_range.mp hj)]
      _ = _ := sum_subset (range_mono hw) (by
        intro j _ hj
        rw [padded, if_neg (by simpa using hj), zero_mul])
  have dot (n : ℕ) : (∑ j ∈ range n, padded r j * x j) % 2 =
      (∑ j ∈ range n, padded r j % 2 * (x j % 2)) % 2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, Int.add_emod, ih, Int.mul_emod,
        ← Int.add_emod]
  rw [pad, dot]
  simp only [sum_range_succ, sum_range_zero, zero_add]

private theorem shifted_mark {r : Rule} {a : ℕ → ℤ} (hs : r.total = 1)
    (hu : r.u % 2 = 0) (z : ℤ) (i : ℕ) :
    (r.old a i - z) % 2 = (∑ j ∈ range r.h, r.c j * (a (i+j) - z)) % 2 := by
  have eq : r.old a i - z =
      (∑ j ∈ range r.h, r.c j * (a (i+j) - z)) + r.u * (a (i+r.h)-z) := by
    unfold Rule.old Rule.mark
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    unfold Rule.total at hs
    linear_combination z * hs
  rw [eq, Int.add_emod, Int.mul_emod, hu, zero_mul, Int.zero_emod, add_zero,
    Int.emod_emod]

/-- Singletons would force adjacent ones. Of the four possible triples
of indices, only the consecutive ones are compatible with five equations. -/
private theorem parity_word (c p : ℕ → ℤ)
    (bit : ∀ j, c j = 0 ∨ c j = 1)
    (weight : (c 0 + c 1 + c 2 + c 3) % 2 = 1)
    (digit : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (adj : ∀ k ≤ 6, p k + p (k+1) ≤ 1)
    (eq : ∀ k ≤ 4, (c 0 * p k + c 1 * p (k+1) + c 2 * p (k+2) + c 3 * p (k+3)) % 2 = 1) :
    p 1 + p 2 + p 3 = 1 ∧ p 2 + p 3 + p 4 = 1 := by
  have row (k : ℕ) (hk : k ≤ 4) :
      c 0 * p k + c 1 * p (k+1) + c 2 * p (k+2) + c 3 * p (k+3) = 1 := by
    have bound (j m : ℕ) : 0 ≤ c j * p m ∧ c j * p m ≤ p m := by
      rcases bit j with h | h <;> rw [h] <;> simp [digit m]
    have a := adj k (by omega)
    have b : p (k+2) + p (k+3) ≤ 1 := adj (k+2) (by omega)
    have e := eq k hk
    have h0 := bound 0 k
    have h1 := bound 1 (k+1)
    have h2 := bound 2 (k+2)
    have h3 := bound 3 (k+3)
    omega
  have e0 := row 0 (by decide)
  have e1 := row 1 (by decide)
  have e2 := row 2 (by decide)
  have e3 := row 3 (by decide)
  have e4 := row 4 (by decide)
  have a0 := adj 0 (by decide)
  have a1 := adj 1 (by decide)
  have a2 := adj 2 (by decide)
  have a3 := adj 3 (by decide)
  have a4 := adj 4 (by decide)
  have a5 := adj 5 (by decide)
  have a6 := adj 6 (by decide)
  have d0 := digit 0
  have d1 := digit 1
  have d2 := digit 2
  have d3 := digit 3
  have d4 := digit 4
  have d5 := digit 5
  have d6 := digit 6
  have d7 := digit 7
  simp only [Nat.reduceAdd] at e0 e1 e2 e3 e4 a0 a1 a2 a3 a4 a5 a6
  rcases bit 0 with h0 | h0 <;> rcases bit 1 with h1 | h1 <;>
    rcases bit 2 with h2 | h2 <;> rcases bit 3 with h3 | h3 <;>
    simp only [h0, h1, h2, h3, zero_mul, one_mul] at weight e0 e1 e2 e3 e4 <;> omega

/-- A finite window inside a progression of step two. Every term of the
opposite parity to z has a unit gap after it. If all completed marks in
the window have this opposite parity, three internal gaps sum to four. -/
theorem local_two {r : Rule} {a : ℕ → ℤ} (g : Greedy r a) (hs : r.total = 1)
    (hu : |r.u| = 2) (hw : r.h ≤ 4) (z : ℤ) (i : ℕ)
    (steps : ∀ k : ℕ, k ≤ 14 → gap a (i+k) ≤ 2 ∧
      ((a (i+k)-z)%2 = 1 → gap a (i+k) = 1))
    (odd : ∀ k : ℕ, k ≤ 10 → (r.old a (i+k)-z)%2 = 1) :
    a (i+1+3) = a (i+1)+4 := by
  let c (j : ℕ) := padded r j % 2
  let p (j : ℕ) := (a (i+j)-z) % 2
  have even : r.u % 2 = 0 := by
    rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at hu
    omega
  have weight : (c 0 + c 1 + c 2 + c 3) % 2 = 1 := by
    have h := dot_parity r hw (fun _ => 1)
    simp at h
    unfold Rule.total at hs
    unfold c
    omega
  have row (k : ℕ) (hk : k ≤ 4) :
      (c 0 * p k + c 1 * p (k+1) + c 2 * p (k+2) + c 3 * p (k+3)) % 2 = 1 := by
    have h := odd k (by omega)
    rw [shifted_mark hs even, dot_parity r hw] at h
    simpa only [Nat.add_zero, Nat.add_assoc] using h
  -- The two endpoint bits and the length of an elementary gap sum to two.
  have edge (k : ℕ) (hk : k ≤ 6) : p k + p (k+1) + gap a (i+k) = 2 := by
    obtain ⟨small, unit⟩ := steps k (by omega)
    have pos := g.step (i+k)
    simp only [p, ← Nat.add_assoc, gap] at small unit ⊢
    omega
  have adj (k : ℕ) (hk : k ≤ 6) : p k + p (k+1) ≤ 1 := by
    have h := edge k hk
    have pos := g.step (i+k)
    unfold gap at h
    omega
  have word := parity_word c p (fun j => Int.emod_two_eq_zero_or_one _)
    weight (fun j => by unfold p; omega) adj row
  have e1 := edge 1 (by decide)
  have e2 := edge 2 (by decide)
  have e3 := edge 3 (by decide)
  simp only [gap, Nat.add_assoc, Nat.reduceAdd] at e1 e2 e3 ⊢
  omega

end SignedGreedy
