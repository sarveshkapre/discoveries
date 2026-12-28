import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Avoiding complementary pairs in every four-letter window

Both column recurrences proposed by Robert Israel for R. H. Hardin's
A246479. A letter is special if it is its own complement. On the other
letters only the equality pattern of the last three matters.
-/

open Finset

namespace NoComplement

abbrev Letter (k : ℕ) := Fin (k + 1)
variable {k : ℕ}

private def partner (x : Letter k) : Letter k := ⟨k - x.val, by omega⟩

private theorem partner_iff (x y : Letter k) :
    partner x = y ↔ x.val + y.val = k := by
  rw [Fin.ext_iff]
  simp only [partner]
  omega

private def special (x : Letter k) : Prop := x.val + x.val = k

private instance (x : Letter k) : Decidable (special x) :=
  inferInstanceAs (Decidable (x.val + x.val = k))

def triple (x y z : Letter k) : Prop :=
  x.val + y.val ≠ k ∧ x.val + z.val ≠ k ∧ y.val + z.val ≠ k

private instance (x y z : Letter k) : Decidable (triple x y z) := by
  unfold triple
  infer_instance

private def available (x y z : Letter k) : Finset (Letter k) :=
  univ \ ({x, y, z} : Finset _).image partner

private theorem mem_available (x y z w : Letter k) :
    w ∈ available x y z ↔
      x.val + w.val ≠ k ∧ y.val + w.val ≠ k ∧ z.val + w.val ≠ k := by
  simp [available, eq_comm (a := w), partner_iff, not_or]

private theorem choices (x y z : Letter k) :
    ((available x y z).card : ℤ) = (k : ℤ) + 1 - ({x, y, z} : Finset _).card := by
  have inj : Function.Injective (@partner k) := by
    intro x y h
    rw [Fin.ext_iff] at h ⊢
    simp only [partner] at h
    omega
  have h := card_le_univ (({x, y, z} : Finset _).image partner)
  rw [available, card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub h,
    card_image_of_injective _ inj]
  simp

private def extra (k : ℕ) : ℤ := if k % 2 = 0 then 1 else 0

private theorem special_choices (x y z : Letter k) (a : ℤ) :
    (∑ w ∈ available x y z, if special w then a else 0) =
    if special x ∨ special y ∨ special z then 0 else extra k * a := by
  by_cases h : k % 2 = 0
  · let mid : Letter k := ⟨k / 2, by omega⟩
    have e (w : Letter k) : special w ↔ w = mid := by
      rw [special, Fin.ext_iff]
      simp only [mid]
      omega
    simp_rw [e]
    rw [sum_ite_eq', extra, if_pos h, one_mul]
    simp only [mem_available, Fin.ext_iff, mid]
    split_ifs <;> first | rfl | omega
  · have e (w : Letter k) : ¬special w := by unfold special; omega
    simp [extra, h, e]

/-- The ten suffix types, with star denoting the special letter.
The type aab includes aba, which has the same continuation count. -/
private structure WeightsOf (R : Type) where
  aaa : R
  aab : R
  abb : R
  abc : R
  starAA : R
  starAB : R
  aStarA : R
  aStarB : R
  aaStar : R
  abStar : R

private abbrev Weights := WeightsOf ℤ

private def value {R : Type} (v : WeightsOf R) (x y z : Letter k) : R :=
  if special x then if y = z then v.starAA else v.starAB
  else if special y then if x = z then v.aStarA else v.aStarB
  else if special z then if x = y then v.aaStar else v.abStar
  else if y = z then if x = y then v.aaa else v.abb
  else if x = y ∨ x = z then v.aab else v.abc

private def step (h f : ℤ) (v : Weights) : Weights where
  aaa := v.aaa + (h - 2) * v.aab + f * v.aaStar
  aab := v.aab + v.abb + (h - 4) * v.abc + f * v.abStar
  abb := v.aaa + (h - 3) * v.aab + f * v.aaStar
  abc := v.aab + v.abb + (h - 5) * v.abc + f * v.abStar
  starAA := v.aaa + (h - 2) * v.aab
  starAB := v.aab + v.abb + (h - 4) * v.abc
  aStarA := v.starAA + (h - 2) * v.starAB
  aStarB := v.starAA + (h - 3) * v.starAB
  aaStar := v.aStarA + (h - 2) * v.aStarB
  abStar := v.aStarA + (h - 3) * v.aStarB

private def base (v : Weights) (y z : Letter k) : ℤ :=
  if special y then v.starAB else if special z then v.aStarB
  else if y = z then v.aab else v.abc

private def hitY (v : Weights) (y z : Letter k) : ℤ :=
  if y = z then 0 else if special z then v.aStarA - v.aStarB else v.aab - v.abc

private def hitZ (v : Weights) (y z : Letter k) : ℤ :=
  if special y then v.starAA - v.starAB
  else if y = z then v.aaa - v.aab else v.abb - v.abc

private def hitStar (v : Weights) (y z : Letter k) : ℤ :=
  if y = z then v.aaStar - v.aab else v.abStar - v.abc

private theorem classify (v : Weights) (x y z w : Letter k) (hw : w ∈ available x y z) :
    value v y z w = base v y z + (if w = y then hitY v y z else 0) +
      (if w = z then hitZ v y z else 0) + (if special w then hitStar v y z else 0) := by
  rw [mem_available] at hw
  by_cases wy : w = y
  · subst w
    have hy : ¬special y := hw.2.1
    by_cases yz : y = z
    · subst z
      simp [value, base, hitZ, hitY, hy]
    · simp [value, base, hitY, hy, yz, Ne.symm yz]
      split <;> ring
  by_cases wz : w = z
  · subst w
    have hz : ¬special z := hw.2.2
    simp [value, base, hitZ, hz, wy, Ne.symm wy]
    split <;> ring
  by_cases hs : special w
  · have hy : ¬special y := by unfold special at *; omega
    have hz : ¬special z := by unfold special at *; omega
    simp [value, base, hitStar, hy, hz, hs, wy, wz]
    split <;> ring
  simp [value, base, hs, wy, wz, Ne.symm wz, Ne.symm wy]

private theorem next_value (v : Weights) (x y z : Letter k) (t : triple x y z) :
    ∑ w ∈ available x y z, value v y z w =
      value (step (k + 1 - extra k) (extra k) v) x y z := by
  have hy : y ∈ available x y z ↔ ¬special y := by
    rw [mem_available]
    unfold triple at t
    unfold special
    omega
  have hz : z ∈ available x y z ↔ ¬special z := by
    rw [mem_available]
    unfold triple at t
    unfold special
    omega
  rw [sum_congr rfl (classify v x y z)]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, choices, sum_ite_eq', hy, hz,
    special_choices]
  have onlyOne {a b : Letter k} (h : a.val + b.val ≠ k) (ha : special a) :
      ¬special b := by unfold special at *; omega
  have eqs : (#{x, y, z} : ℕ) =
      (if x = y ∨ x = z then 0 else 1) + (if y = z then 1 else 2) := by
    by_cases e : x = y ∨ x = z
    · rw [if_pos e, insert_eq_of_mem (show x ∈ ({y, z} : Finset _) by simp [e])]
      by_cases h : y = z <;> simp [h]
    · rw [if_neg e, card_insert_of_notMem (show x ∉ ({y, z} : Finset _) by simpa using e)]
      by_cases h : y = z <;> simp [h, add_comm]
  rw [eqs]
  have sx (h : special x) : ¬special y ∧ ¬special z ∧ x ≠ y ∧ x ≠ z :=
    ⟨onlyOne t.1 h, onlyOne t.2.1 h, by rintro rfl; exact t.1 h,
      by rintro rfl; exact t.2.1 h⟩
  have sy (h : special y) : ¬special z ∧ x ≠ y ∧ y ≠ z :=
    ⟨onlyOne t.2.2 h, by rintro rfl; exact t.1 h, by rintro rfl; exact t.2.2 h⟩
  have sz (h : special z) : x ≠ z ∧ y ≠ z :=
    ⟨by rintro rfl; exact t.2.1 h, by rintro rfl; exact t.2.2 h⟩
  have one {w : Letter k} (h : special w) : extra k = 1 := by
    unfold special at h
    rw [extra, if_pos (by omega)]
  by_cases ex : special x
  · obtain ⟨ey, ez, xy, xz⟩ := sx ex
    by_cases yz : y = z <;>
      simp [base, hitY, hitZ, value, step, one ex, ex, ey, ez, xy, xz, yz] <;> ring
  by_cases ey : special y
  · obtain ⟨ez, xy, yz⟩ := sy ey
    by_cases xz : x = z <;>
      simp [base, hitZ, value, step, one ey, ex, ey, ez, xy, xz, yz] <;> ring
  by_cases ez : special z
  · obtain ⟨xz, yz⟩ := sz ez
    by_cases xy : x = y <;>
      simp [base, hitY, value, step, one ez, ex, ey, ez, xy, xz, yz] <;> ring
  by_cases yz : y = z
  · subst z
    by_cases xy : x = y <;>
      simp [base, hitY, hitZ, hitStar, value, step, ex, ey, xy] <;> ring
  by_cases e : x = y ∨ x = z <;>
    simp [base, hitY, hitZ, hitStar, value, step, ex, ey, ez, e, yz] <;> ring

/-- Check all pairs ending at each subsequent letter, in order. -/
def valid : (n : ℕ) → Letter k → Letter k → Letter k → (Fin n → Letter k) → Bool
  | 0, _, _, _, _ => true
  | n + 1, x, y, z, u =>
    decide (u 0 ∈ available x y z) && valid n y z (u 0) (Fin.tail u)

abbrev Word (n k : ℕ) :=
  Letter k × Letter k × Letter k × (Fin n → Letter k)

/-- A246479, using the first three letters and the n-letter tail.
At n = 0 we use the extension counting legal triples. -/
def T (n k : ℕ) : ℤ :=
  Fintype.card {u : Word n k // triple u.1 u.2.1 u.2.2.1 ∧
    valid n u.1 u.2.1 u.2.2.1 u.2.2.2}

private def tails (n : ℕ) (x y z : Letter k) : ℤ :=
  ∑ u : Fin n → Letter k, if valid n x y z u then 1 else 0

private theorem tails_next (n : ℕ) (x y z : Letter k) :
    tails (n + 1) x y z = ∑ w ∈ available x y z, tails n y z w := by
  have split (f : (Fin (n + 1) → Letter k) → ℤ) :
      ∑ b, f b = ∑ x : Letter k, ∑ y : Fin n → Letter k, f (Fin.cons x y) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Letter k)).sum_comp f,
      Fintype.sum_prod_type]
    rfl
  unfold tails
  rw [split, ← sum_filter_of_ne (p := fun w => w ∈ available x y z)]
  · simp only [valid, Fin.cons_zero, Fin.tail_cons, Bool.and_eq_true, decide_eq_true_eq,
      ite_and, sum_ite_irrel, sum_const_zero, filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun w hw => by rw [if_pos hw]
  · intro w _ hn
    by_contra hw
    simp [valid, hw] at hn

private theorem continue_triple (x y z w : Letter k) (h : triple x y z)
    (hw : w ∈ available x y z) : triple y z w :=
  ⟨h.2.2, ((mem_available _ _ _ _).mp hw).2⟩

private def weights (h f : ℤ) : ℕ → Weights
  | 0 => ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
  | n + 1 => step h f (weights h f n)

private theorem transfer (n : ℕ) (x y z : Letter k) (h : triple x y z) :
    tails n x y z = value (weights (k + 1 - extra k) (extra k) n) x y z := by
  induction n generalizing x y z with
  | zero => simp [tails, valid, weights, value]
  | succ n ih =>
    rw [tails_next, weights, ← next_value _ x y z h]
    exact sum_congr rfl fun w hw => ih y z w (continue_triple x y z w h hw)

/-- Homogeneous linear identities applied to sequences starting at n. -/
private def dot : List ℤ → (ℕ → ℤ) → ℕ → ℤ
  | [], _, _ => 0
  | c :: cs, u, n => c * u n + dot cs u (n + 1)

private theorem dot_sum {α : Type} (s : Finset α) (cs : List ℤ)
    (u : α → ℕ → ℤ) (n : ℕ) :
    dot cs (fun i => ∑ a ∈ s, u a i) n = ∑ a ∈ s, dot cs (u a) n := by
  induction cs generalizing n with
  | nil => simp [dot]
  | cons c cs ih => rw [dot, ih, mul_sum, ← sum_add_distrib]; rfl

private theorem total (n k : ℕ) :
    T n k = ∑ p ∈ univ.filter (fun p : Letter k × Letter k × Letter k =>
        triple p.1 p.2.1 p.2.2), tails n p.1 p.2.1 p.2.2 := by
  rw [T, Fintype.card_subtype, ← sum_boole, sum_filter]
  simp only [Word, Fintype.sum_prod_type, tails, ite_and, sum_ite_irrel, sum_const_zero]

private theorem propagate (cs : List ℤ)
    (h0 : ∀ x y z : Letter k, triple x y z →
      dot cs (fun i => value (weights (k + 1 - extra k) (extra k) i) x y z) 0 = 0)
    (n : ℕ) : dot cs (fun i => T i k) n = 0 := by
  have h (m : ℕ) (x y z : Letter k) (h : triple x y z) :
      dot cs (fun i => tails i x y z) m = 0 := by
    induction m generalizing x y z with
    | zero => simp_rw [transfer _ x y z h]; exact h0 x y z h
    | succ m ih =>
      have shift (l : List ℤ) (u : ℕ → ℤ) (b : ℕ) :
          dot l u (b + 1) = dot l (fun i => u (i + 1)) b := by
        induction l generalizing b with
        | nil => rfl
        | cons c cs ih => rw [dot, dot, ih]
      rw [shift]
      simp_rw [tails_next]
      rw [dot_sum]
      exact sum_eq_zero fun w hw => ih y z w (continue_triple x y z w h hw)
  simp_rw [total]
  rw [dot_sum]
  exact sum_eq_zero fun p hp => h _ _ _ _ (mem_filter.mp hp).2

private def oddCoeffs (k : ℤ) : List ℤ := [1, k - 2, 2, k - 2, -1]

private def evenCoeffs (k : ℤ) : List ℤ :=
  [1, k - 2, 1, k ^ 2 - 4 * k + 6, k ^ 3 - 7 * k ^ 2 + 19 * k - 19,
    3 * k ^ 2 - 11 * k + 13, k ^ 3 - 6 * k ^ 2 + 15 * k - 13,
    k - 3, 2, k - 3, -1]

/- Small polynomial certificates. The lists store coefficients from
constant term up. No interpolation or bound on the alphabet is used. -/

private abbrev P := List ℤ

private def eval (u : ℤ) : P → ℤ
  | [] => 0
  | a :: p => a + u * eval u p

private def plus : P → P → P
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: plus p q

private def times : P → P → P
  | [], _ => []
  | a :: p, q => plus (q.map (a * ·)) (0 :: times p q)

private theorem eval_add (u : ℤ) (p q : P) : eval u (plus p q) = eval u p + eval u q := by
  induction p generalizing q with
  | nil => simp [eval, plus]
  | cons a p ih =>
    cases q with
    | nil => simp [eval, plus]
    | cons b q => rw [plus, eval, ih, eval, eval]; ring

private theorem eval_mul (u : ℤ) (p q : P) : eval u (times p q) = eval u p * eval u q := by
  have scale (a : ℤ) : eval u (q.map (a * ·)) = a * eval u q := by
    induction q with
    | nil => simp [eval]
    | cons b q ih => rw [List.map_cons, eval, ih, eval]; ring
  induction p with
  | nil => simp [eval, times]
  | cons a p ih => rw [times, eval_add, scale, eval, ih, eval]; ring

private def pdot : List P → (ℕ → P) → ℕ → P
  | [], _, _ => []
  | c :: cs, v, n => plus (times c (v n)) (pdot cs v (n + 1))

private theorem eval_dot (u : ℤ) (cs : List P) (v : ℕ → P) (n : ℕ) :
    eval u (pdot cs v n) = dot (cs.map (eval u)) (fun i => eval u (v i)) n := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih => rw [pdot, eval_add, eval_mul, ih, List.map_cons, dot]

private def subst (u : ℤ) (p : WeightsOf P) : Weights :=
  ⟨eval u p.aaa, eval u p.aab, eval u p.abb, eval u p.abc, eval u p.starAA,
    eval u p.starAB, eval u p.aStarA, eval u p.aStarB, eval u p.aaStar, eval u p.abStar⟩

private def advance (f : ℤ) (v : WeightsOf P) : WeightsOf P :=
  let m := fun (a : ℤ) (p : P) => times [1 - f - a, 1] p
  let s := fun (p : P) => times [f] p
  ⟨plus (plus v.aaa (m 2 v.aab)) (s v.aaStar),
   plus (plus (plus v.aab v.abb) (m 4 v.abc)) (s v.abStar),
   plus (plus v.aaa (m 3 v.aab)) (s v.aaStar),
   plus (plus (plus v.aab v.abb) (m 5 v.abc)) (s v.abStar),
   plus v.aaa (m 2 v.aab), plus (plus v.aab v.abb) (m 4 v.abc),
   plus v.starAA (m 2 v.starAB), plus v.starAA (m 3 v.starAB),
   plus v.aStarA (m 2 v.aStarB), plus v.aStarA (m 3 v.aStarB)⟩

private def symbolic (f : ℤ) : ℕ → WeightsOf P
  | 0 => ⟨[1], [1], [1], [1], [1], [1], [1], [1], [1], [1]⟩
  | i + 1 => advance f (symbolic f i)

private theorem eval_symbolic (u f : ℤ) (n : ℕ) :
    subst u (symbolic f n) = weights (u + 1 - f) f n := by
  induction n with
  | zero => simp [subst, symbolic, eval, weights]
  | succ n ih =>
    rw [symbolic, weights, ← ih]
    simp only [subst, advance, eval_add, eval_mul, eval, step, WeightsOf.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring⟩

private def oddP : List P := [[1], [-2, 1], [2], [-2, 1], [-1]]

private def evenP : List P :=
  [[1], [-2, 1], [1], [6, -4, 1], [-19, 19, -7, 1], [13, -11, 3],
    [-13, 15, -6, 1], [-3, 1], [2], [-3, 1], [-1]]

private def vanished (p : P) : Bool := p.all (· == 0)

private theorem eval_zero (u : ℤ) (p : P) (h : vanished p) : eval u p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp [vanished] at h
    simp [eval, h.1, ih (by simpa [vanished] using h.2)]

private theorem certificate (cs : List P) (f : ℤ) (x y z : Letter k)
    (h : vanished (pdot cs (fun i => value (symbolic f i) x y z) 0)) :
    dot (cs.map (eval k)) (fun i => value (weights (k + 1 - f) f i) x y z) 0 = 0 := by
  have aux (p : WeightsOf P) :
      eval k (value p x y z) = value (subst k p) x y z := by
    unfold value
    split_ifs <;> rfl
  have e := eval_zero k _ h
  rw [eval_dot] at e
  simp_rw [aux, eval_symbolic] at e
  exact e

private theorem odd_eval (u : ℤ) : oddP.map (eval u) = oddCoeffs u := by
  simp only [oddP, List.map_cons, List.map_nil, eval, oddCoeffs, List.cons.injEq]
  simp
  ring

private theorem even_eval (u : ℤ) : evenP.map (eval u) = evenCoeffs u := by
  simp only [evenP, List.map_cons, List.map_nil, eval, evenCoeffs, List.cons.injEq]
  simp
  repeat' first | constructor | ring1

/-- Robert Israel's odd-column recurrence. It also holds for k = 1 and 3. -/
theorem odd_column (n k : ℕ) (hk : k % 2 = 1) :
    T (n + 4) k = (k - 2 : ℤ) * T (n + 3) k + 2 * T (n + 2) k +
      (k - 2 : ℤ) * T (n + 1) k + T n k := by
  have h : dot (oddCoeffs k) (fun i => T i k) n = 0 := by
    apply propagate
    intro x y z _
    have he (u : Letter k) : ¬special u := by unfold special; omega
    rw [← odd_eval]
    simp only [extra, hk, Nat.one_ne_zero, if_false]
    apply certificate
    simp only [value, he, if_false]
    split_ifs <;> decide +kernel
  simp only [oddCoeffs, dot] at h
  linear_combination -h

/-- Robert Israel's even-column recurrence. No lower cutoff on k is needed. -/
theorem even_column (n k : ℕ) (hk : k % 2 = 0) :
    T (n + 10) k = (k - 3 : ℤ) * T (n + 9) k + 2 * T (n + 8) k +
      (k - 3 : ℤ) * T (n + 7) k + ((k : ℤ) ^ 3 - 6 * k ^ 2 + 15 * k - 13) * T (n + 6) k +
      (3 * (k : ℤ) ^ 2 - 11 * k + 13) * T (n + 5) k +
      ((k : ℤ) ^ 3 - 7 * k ^ 2 + 19 * k - 19) * T (n + 4) k +
      ((k : ℤ) ^ 2 - 4 * k + 6) * T (n + 3) k + T (n + 2) k +
      (k - 2 : ℤ) * T (n + 1) k + T n k := by
  have h : dot (evenCoeffs k) (fun i => T i k) n = 0 := by
    apply propagate
    intro x y z _
    rw [← even_eval]
    simp only [extra, hk, if_true]
    apply certificate
    unfold value
    split_ifs <;> decide +kernel
  simp only [evenCoeffs, dot] at h
  linear_combination -h

/-- The four small columns have shorter annihilators. We check the initial
identities on legal triples and use the same propagation for all n. -/
theorem first_column (n : ℕ) : T (n + 1) 1 = T n 1 := by
  have h : dot [1, -1] (fun i => T i 1) n = 0 := by
    apply propagate
    decide +kernel
  simp only [dot] at h
  linear_combination -h

/-- The empirical recurrence in A246473. -/
theorem second_column (n : ℕ) : T (n + 4) 2 = T (n + 3) 2 + T n 2 := by
  have h : dot [1, 0, 0, 1, -1] (fun i => T i 2) n = 0 := by
    apply propagate
    decide +kernel
  simp only [dot] at h
  linear_combination -h

/-- The empirical recurrence in A246474. -/
theorem third_column (n : ℕ) : T (n + 3) 3 = 2 * T (n + 2) 3 + T n 3 := by
  have h : dot [1, 0, 2, -1] (fun i => T i 3) n = 0 := by
    apply propagate
    decide +kernel
  simp only [dot] at h
  linear_combination -h

/-- The empirical recurrence in A246475. -/
theorem fourth_column (n : ℕ) :
    T (n + 9) 4 = 2 * T (n + 8) 4 + T (n + 6) 4 + 14 * T (n + 5) 4 +
      3 * T (n + 4) 4 + 6 * T (n + 3) 4 + T (n + 1) 4 + T n 4 := by
  have h : dot [1, 1, 0, 6, 3, 14, 1, 0, 2, -1] (fun i => T i 4) n = 0 := by
    apply propagate
    decide +kernel
  simp only [dot] at h
  linear_combination -h

end NoComplement
