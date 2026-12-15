import Std

/-!
Exact arithmetic core of a refinement of the leading constant in
Bhandari--Khetan, arXiv:2611.33212v1, Section 3.

This file does NOT formalize the geometry of holes, the coherence lemma,
the projection collision estimate, or the asymptotic probability estimates.
Those are explicit external hypotheses in the aggregate theorem.
-/
namespace TrifferentUpper

/-- Pascal's definition of the binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- The bounds on isolated triples proved in the source, Equation (33).
For d = 0,1,2 there are no triples; for d = 3 there is at most one;
for d = 4 there are at most four; for d ≥ 5 the isolated triples are disjoint. -/
def LocalCap (d i : Nat) : Prop :=
  (d < 3 → i = 0) ∧
  (d = 3 → i ≤ 1) ∧
  (d = 4 → i ≤ 4) ∧
  (5 ≤ d → 3 * i ≤ d)

theorem binom_two_monotone (n : Nat) : binom n 2 ≤ binom (n+1) 2 := by
  change binom n 2 ≤ binom n 1 + binom n 2
  omega

theorem binom_two_ge_fifteen (n : Nat) : 6 ≤ n → 15 ≤ binom n 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
      intro h
      by_cases hn : 6 ≤ n
      · have hi := ih hn
        have hm := binom_two_monotone n
        omega
      · have he : n = 5 := by omega
        subst n
        decide

/-- Equivalent to (n-6)(n-5)(n+8) ≥ 0 for n ≥ 6,
proved by Pascal recurrence, without nonlinear automation. -/
theorem binom_three_linear (n : Nat) : 6 ≤ n → 20 * n ≤ 80 + 2 * binom n 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
      intro h
      by_cases hn : 6 ≤ n
      · have hi := ih hn
        have ht := binom_two_ge_fifteen n hn
        change 20 * (n + 1) ≤ 80 + 2 * (binom n 2 + binom n 3)
        omega
      · have he : n = 5 := by omega
        subst n
        decide

/-- Supporting line, sharp at (d,i) = (4,4) and (6,2). -/
theorem local_degree_charge (d i : Nat) (h : LocalCap d i) :
    19 * d + 3 * i ≤ 80 + 2 * binom d 3 := by
  by_cases hn : 6 ≤ d
  · have hb := binom_three_linear d hn
    have hi : 3 * i ≤ d := h.2.2.2 (by omega)
    omega
  · have hs : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hs with hd | hd | hd | hd | hd | hd
    all_goals subst d
    all_goals simp_all [LocalCap, binom]
    all_goals omega

/-- Sum of contact degrees in a finite list of holes. -/
def degreeSum : List (Nat × Nat) → Nat
  | [] => 0
  | x :: xs => x.1 + degreeSum xs

/-- Sum of isolated-triple counts in a finite list of holes. -/
def isolatedSum : List (Nat × Nat) → Nat
  | [] => 0
  | x :: xs => x.2 + isolatedSum xs

/-- Sum of the numbers of three-subsets of contact directions. -/
def tripleSum : List (Nat × Nat) → Nat
  | [] => 0
  | x :: xs => binom x.1 3 + tripleSum xs

theorem aggregate_degree_charge (xs : List (Nat × Nat))
    (caps : ∀ x ∈ xs, LocalCap x.1 x.2) :
    19 * degreeSum xs + 3 * isolatedSum xs ≤
      80 * xs.length + 2 * tripleSum xs := by
  induction xs with
  | nil => simp [degreeSum, isolatedSum, tripleSum]
  | cons x xs ih =>
      have hx := local_degree_charge x.1 x.2 (caps x (by simp))
      have ht := ih (by
        intro y hy
        exact caps y (by simp [hy]))
      simp only [degreeSum, isolatedSum, tripleSum, List.length_cons]
      omega

/-- The arithmetic conclusion from the exact representation identities
sum binom(d_q,3)=3H and sum I(q)=2H+H0.
The geometric proofs of these identities remain external hypotheses. -/
theorem hole_charge (xs : List (Nat × Nat)) (H H0 : Nat)
    (caps : ∀ x ∈ xs, LocalCap x.1 x.2)
    (representations : tripleSum xs = 3 * H)
    (isolation : isolatedSum xs = 2 * H + H0) :
    19 * degreeSum xs + 3 * H0 ≤ 80 * xs.length := by
  have hc := aggregate_degree_charge xs caps
  omega

theorem hole_charge_weak (xs : List (Nat × Nat)) (H H0 : Nat)
    (caps : ∀ x ∈ xs, LocalCap x.1 x.2)
    (representations : tripleSum xs = 3 * H)
    (isolation : isolatedSum xs = 2 * H + H0) :
    19 * degreeSum xs ≤ 80 * xs.length := by
  have hc := hole_charge xs H H0 caps representations isolation
  omega

/-- Equality in the supporting line at both extremal local states. -/
theorem local_sharp_four : 19 * 4 + 3 * 4 = 80 + 2 * binom 4 3 := by decide
theorem local_sharp_six : 19 * 6 + 3 * 2 = 80 + 2 * binom 6 3 := by decide

/-- Feasible abstract moment data. This is NOT asserted to be a trifferent code. -/
def extremalMomentData : List (Nat × Nat) :=
  List.replicate 17 (4, 4) ++ List.replicate 2 (6, 2)

theorem moment_data_certificate :
    extremalMomentData.length = 19 ∧
    degreeSum extremalMomentData = 80 ∧
    isolatedSum extremalMomentData = 72 ∧
    tripleSum extremalMomentData = 108 ∧
    (∀ x ∈ extremalMomentData, LocalCap x.1 x.2) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro x hx
  simp [extremalMomentData] at hx
  rcases hx with hx | hx
  all_goals subst x
  all_goals simp [LocalCap]

#print axioms moment_data_certificate

#print axioms local_degree_charge
#print axioms aggregate_degree_charge
#print axioms hole_charge
#print axioms hole_charge_weak
end TrifferentUpper
