module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import CircleConstructionData
public import Statement
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace CircleSharing

open CircleConstructionData
open scoped BigOperators

def digit (rows : Array Nat) (row col : Nat) : F :=
  (((rows[row]! >>> (7 * col)) % 128 : ℕ) : F)

def A (i : Fin 56) (j : Fin 43) : F := digit matrix i.val j.val

def R (k : Fin 7) (j : Fin 5) (i : Fin 56) : F :=
  digit recovery (5 * k.val + j.val) i.val

def B (u : Fin 14) (j : Fin 5) (c : Fin 43) : F :=
  digit secrecy (5 * u.val + j.val) c.val

def runMask (k : Fin 7) : Nat :=
  #[31, 62, 124, 121, 115, 103, 79][k.val]!

def badMask (u : Fin 14) : Nat :=
  #[47, 55, 59, 61, 87, 91, 93, 94, 107, 109, 110, 117, 118, 122][u.val]!

def share (x : Dealer) (i : Fin 56) : F := ∑ c, A i c * x c

def recoverEntry (k : Fin 7) (j : Fin 5) (c : Fin 43) : F :=
  ∑ i, R k j i * A i c

def privacyEntry (u : Fin 14) (j : Fin 5) (i : Fin 56) : F :=
  ∑ c, A i c * B u j c

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem recoveryEntries (k : Fin 7) :
    (∀ (j : Fin 5) (c : Fin 43), recoverEntry k j c = if c = secretIndex j then 1 else 0) ∧
    (∀ (j : Fin 5) (i : Fin 56), visible (runMask k) i = false → R k j i = 0) := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem privacyEntries (u : Fin 14) :
    (∀ (j : Fin 5) (i : Fin 56), visible (badMask u) i = true → privacyEntry u j i = 0) ∧
    (∀ j l : Fin 5, B u j (secretIndex l) = if j = l then 1 else 0) := by
  fin_cases u <;> decide +kernel

theorem recover (k : Fin 7) (j : Fin 5) (x : Dealer) :
    ∑ i, R k j i * share x i = x (secretIndex j) := by
  calc
    _ = ∑ i : Fin 56, ∑ c : Fin 43, (R k j i * A i c) * x c := by
      simp only [share, Finset.mul_sum, mul_assoc]
    _ = ∑ c : Fin 43, recoverEntry k j c * x c := by
      rw [Finset.sum_comm]
      simp only [recoverEntry, Finset.sum_mul]
    _ = _ := by simp [fun c => (recoveryEntries k).1 j c]

def shift (u : Fin 14) (delta : Fin 5 → F) (c : Fin 43) : F :=
  ∑ j, B u j c * delta j

theorem shiftSecret (u : Fin 14) (delta : Fin 5 → F) (j : Fin 5) :
    shift u delta (secretIndex j) = delta j := by
  simp [shift, fun l => (privacyEntries u).2 l j]

/-- Translating the random coordinates along with the secret change leaves the
selected shares exactly unchanged. Translation is a bijection on random seeds. -/
theorem shiftView (u : Fin 14) (delta : Fin 5 → F) (x : Dealer)
    (i : Fin 56) (hi : visible (badMask u) i = true) :
    share (fun c => x c + shift u delta c) i = share x i := by
  have hidden : share (shift u delta) i = 0 := by
    calc
      _ = ∑ c : Fin 43, ∑ j : Fin 5, (A i c * B u j c) * delta j := by
        simp only [share, shift, Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin 5, privacyEntry u j i * delta j := by
        rw [Finset.sum_comm]
        simp only [privacyEntry, Finset.sum_mul]
      _ = 0 := by simp [fun j => (privacyEntries u).1 j i hi]
  rw [← add_zero (share x i), ← hidden]
  simp only [share, mul_add, Finset.sum_add_distrib]

def submask (a b : Nat) : Bool := a &&& b == a

theorem includes_mono {a b : Nat} (h : submask a b = true) {i : Fin 56}
    (hi : visible a i = true) : visible b i = true := by
  have hmask : a &&& b = a := beq_iff_eq.mp h
  have hb := congrArg (fun m : Nat => m.testBit (i.val / 8)) hmask
  change a.testBit (i.val / 8) = true at hi
  simp only [Nat.testBit_and, hi, Bool.true_and] at hb
  exact hb

def qualified (mask : Nat) : Bool :=
  (List.finRange 7).any fun k => submask (runMask k) mask

theorem unauthorizedCovered :
    ∀ mask : Fin 128, qualified mask.val = false →
      (List.finRange 14).any (fun u => submask mask.val (badMask u)) = true := by
  decide +kernel

theorem qualifiedDecoder (mask : Fin 128) (hm : qualified mask.val = true)
    (j : Fin 5) : ∃ coeff : Fin 56 → F,
      (∀ i, visible mask.val i = false → coeff i = 0) ∧
      (∀ x : Dealer, ∑ i, coeff i * share x i = x (secretIndex j)) := by
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hm
  refine ⟨R k j, fun i hi => (recoveryEntries k).2 j i ?_, recover k j⟩
  cases h : visible (runMask k) i
  · rfl
  · simp [includes_mono hk h] at hi

/-- Equal-size observation fibers for any two secrets, with an explicit
translation bijection. With uniform dealer randomness this is perfect secrecy. -/
noncomputable def privacyFiberEquiv (mask : Fin 128) (hm : qualified mask.val = false)
    (left right : Fin 5 → F) (observed : Fin 56 → F) :
    Fiber share left mask.val observed ≃ Fiber share right mask.val observed := by
  let existsMax := List.any_eq_true.mp (unauthorizedCovered mask hm)
  let u := Classical.choose existsMax
  have hu := (Classical.choose_spec existsMax).2
  let delta := fun j => right j - left j
  let t := shift u delta
  refine
    { toFun := fun x => ⟨fun c => x.1 c + t c, ?_⟩
      invFun := fun x => ⟨fun c => x.1 c - t c, ?_⟩
      left_inv := fun x => Subtype.ext (funext fun c => add_sub_cancel_right (x.1 c) (t c))
      right_inv := fun x => Subtype.ext (funext fun c => sub_add_cancel (x.1 c) (t c)) }
  · refine ⟨fun j => ?_, fun i hi =>
      (shiftView u delta x.1 i (includes_mono hu hi)).trans (x.property.2 i hi)⟩
    change x.1 (secretIndex j) + shift u delta (secretIndex j) = right j
    rw [shiftSecret, x.property.1 j]
    dsimp [delta]
    abel
  · refine ⟨fun j => ?_, fun i hi => ?_⟩
    · change x.1 (secretIndex j) - shift u delta (secretIndex j) = left j
      rw [shiftSecret, x.property.1 j]
      dsimp [delta]
      abel
    · have h := shiftView u delta (fun c => x.1 c - t c) i (includes_mono hu hi)
      change share (fun c => (x.1 c - t c) + t c) i = _ at h
      simp only [sub_add_cancel] at h
      exact h.symm.trans (x.property.2 i hi)

/-- The packed certificate uses exactly the seven cyclic runs in the statement. -/
private theorem runAgreement : ∀ m : Fin 128, qualified m.val = hasRun m := by
  decide +kernel

theorem eightForFive : EightForFive := by
  refine ⟨A, fun m => ⟨?_, ?_⟩⟩
  · intro hm j
    exact qualifiedDecoder m ((runAgreement m).trans hm) j
  · intro hm s t v
    exact ⟨privacyFiberEquiv m ((runAgreement m).trans hm) s t v⟩

#print axioms eightForFive

end CircleSharing
