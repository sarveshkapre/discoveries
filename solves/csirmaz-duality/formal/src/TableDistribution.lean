import EntropyCone
import Csirmaz175
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Tables 1 and 2 of Csirmaz, "Secret sharing and duality". The analytic
profile of the eight-atom law is expressed as an exact linear form in
eleven logarithms using integral coefficients. -/
namespace CsirmazAudit.Counterexample175
open Finset Real

def rawValues : Fin 32 → ℕ :=
  ![0,55,55,107,55,107,105,155,38,81,80,119,80,119,121,155,
    38,81,80,119,80,119,121,155,72,99,105,131,105,131,137,155]

def rawRank (S : Finset (Fin 5)) : ℕ := rawValues (Fin.ofNat 32 (mask S))

def weights : Fin 8 → ℕ := ![77,182,182,77,105,136,136,105]

def wordCode : Fin 8 → ℕ := ![0,12,18,6,1,5,3,7]

def coordinateBit (i : Fin 5) (a : Fin 8) : Bool := (wordCode a).testBit i.val

theorem total_weight : ∑ a, weights a = 1000 := by decide

noncomputable abbrev tableLaw : ObservationLaw (Fin 5) where
  Row := Fin 8
  finiteRow := inferInstance
  law := ⟨fun a ↦ (weights a : ℝ) / 1000, fun _ ↦ by positivity, by
    rw [← Finset.sum_div, ← Nat.cast_sum, total_weight]
    norm_num⟩
  Alphabet _ := Bool
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate := coordinateBit

def blockWeight (S : Finset (Fin 5)) (a : Fin 8) : ℕ :=
  ∑ b, if ∀ i : Fin 5, i ∈ S → coordinateBit i b = coordinateBit i a then weights b else 0

private theorem table_margin (S : Finset (Fin 5)) (a : Fin 8) :
    margin (tableLaw.restrict S) tableLaw.law.prob (tableLaw.restrict S a) = (blockWeight S a : ℝ) / 1000 := by
  unfold margin blockWeight
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  have iff : tableLaw.restrict S b = tableLaw.restrict S a ↔
      ∀ i : Fin 5, i ∈ S → coordinateBit i b = coordinateBit i a :=
    ⟨fun eq i hi ↦ congrFun eq ⟨i,hi⟩, fun h ↦ funext fun i ↦ h i.val i.property⟩
  change (if tableLaw.restrict S b = tableLaw.restrict S a then (weights b : ℝ) / 1000 else 0) = _
  by_cases h : ∀ i : Fin 5, i ∈ S → coordinateBit i b = coordinateBit i a
  · rw [if_pos (iff.mpr h), if_pos h]
  · rw [if_neg (fun eq ↦ h (iff.mp eq)), if_neg h, zero_div]

private theorem entropy_by_rows {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : A → ℝ) :
    entropy (margin f p) = ∑ a, p a * (-log (margin f p (f a))) := by
  unfold entropy
  simp only [negMulLog, neg_mul_comm]
  have eq (b : B) : margin f p b * (-log (margin f p b)) =
      ∑ a, (if f a = b then p a * (-log (margin f p b)) else 0) := by
    conv_lhs => unfold margin
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : f a = b <;> simp [h, margin]
  simp only [eq]
  rw [Finset.sum_comm]
  simp

def logPrimes : Finset ℕ := {2,3,5,7,11,13,17,37,53,241,409}

def logFactors : ℕ → List ℕ
  | 77 => [7,11]
  | 105 => [3,5,7]
  | 136 => [2,2,2,17]
  | 154 => [2,7,11]
  | 182 => [2,7,13]
  | 241 => [241]
  | 259 => [7,37]
  | 318 => [2,3,53]
  | 336 => [2,2,2,2,3,7]
  | 482 => [2,241]
  | 500 => [2,2,5,5,5]
  | 518 => [2,7,37]
  | 636 => [2,2,3,53]
  | 818 => [2,409]
  | 1000 => [2,2,2,5,5,5]
  | _ => []

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem block_factorization : ∀ (S : Finset (Fin 5)) (a : Fin 8),
    (logFactors (blockWeight S a)).prod = blockWeight S a ∧
    0 < blockWeight S a ∧ ∀ p ∈ logFactors (blockWeight S a), p ∈ logPrimes := by decide

private theorem log_from_factors (n : ℕ) (prod : (logFactors n).prod = n)
    (contained : ∀ p ∈ logFactors n, p ∈ logPrimes) :
    log (n : ℝ) = ∑ p ∈ logPrimes, (List.count p (logFactors n) : ℝ) * log (p : ℝ) := by
  rw [← prod]
  conv_rhs => rw [prod]
  generalize logFactors n = L at contained ⊢
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a ∈ logPrimes := contained _ (by simp)
    have hs : ∀ p ∈ L, p ∈ logPrimes := fun p h ↦ contained _ (by simp [h])
    have prime_pos (p : ℕ) (h : p ∈ logPrimes) : p ≠ 0 := by
      intro e
      subst p
      exact (by decide : 0 ∉ logPrimes) h
    have posProd : (L.prod : ℝ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      exact List.prod_ne_zero (fun hp ↦ prime_pos 0 (hs 0 hp) rfl)
    rw [List.prod_cons, Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (prime_pos a ha)) posProd, ih hs]
    simp only [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    have indicator : (∑ p ∈ logPrimes, (if a = p then log (p : ℝ) else 0)) = log (a : ℝ) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · exact fun h ↦ False.elim (h ha)
    rw [← indicator, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : a = p <;> simp [h]

theorem log_block (S : Finset (Fin 5)) (a : Fin 8) :
    log (blockWeight S a : ℝ) =
        ∑ p ∈ logPrimes, (List.count p (logFactors (blockWeight S a)) : ℝ) * log (p : ℝ) :=
  log_from_factors _ (block_factorization S a).1 (block_factorization S a).2.2

theorem log_thousand : log (1000 : ℝ) =
    ∑ p ∈ logPrimes, (List.count p (logFactors 1000) : ℝ) * log (p : ℝ) :=
  log_from_factors 1000 (by decide) (by decide)

def entropyCoeff (S : Finset (Fin 5)) (p : ℕ) : ℤ :=
  ∑ a : Fin 8, (weights a : ℤ) *
    ((List.count p (logFactors 1000) : ℤ) - List.count p (logFactors (blockWeight S a)))

theorem tableEntropy (S : Finset (Fin 5)) :
    tableLaw.profile S = (∑ p ∈ logPrimes, (entropyCoeff S p : ℝ) * log (p : ℝ)) / 1000 := by
  unfold ObservationLaw.profile
  rw [entropy_by_rows, Finset.sum_div]
  have form (a : Fin 8) :
      -log (margin (tableLaw.restrict S) tableLaw.law.prob (tableLaw.restrict S a)) =
        ∑ p ∈ logPrimes, ((List.count p (logFactors 1000) : ℝ) -
          (List.count p (logFactors (blockWeight S a)) : ℝ)) * log (p : ℝ) := by
    have pos := (block_factorization S a).2.1
    rw [table_margin, log_div (Nat.cast_ne_zero.mpr pos.ne') (by norm_num), neg_sub, log_thousand,
      log_block, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  simp only [form, entropyCoeff, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (Fin 8))) (t := logPrimes)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  ring

#print axioms tableEntropy
end CsirmazAudit.Counterexample175
