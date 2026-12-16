import Std.Tactic

/-!
# ProofBox: a small checked abstract security core

This file proves properties of explicitly defined abstract machines. It does not
prove a hypervisor, cryptography, a network implementation, or refinement of any
concrete ledger. Authority-bearing ledger state is trusted, durable, non-rollbackable
and outside guest snapshots. Ledger steps are serialized at the owner of each
right. A `surrender` step denotes a completed, fenced handback of authority;
timeout or revocation request alone does not justify that step.
-/

namespace ProofBox

/-- Four disjoint locations for each unit of budget. `delegated` includes all
outstanding rights whose eventual use is still chargeable to this budget. -/
structure Ledger where
  free : Nat
  delegated : Nat
  inTransit : Nat
  spent : Nat
  deriving DecidableEq, Repr

def Ledger.total (s : Ledger) : Nat :=
  s.free + s.delegated + s.inTransit + s.spent

def initial (budget : Nat) : Ledger := ⟨budget, 0, 0, 0⟩

/-- Abstract linear accounting transitions. Copying a guest cannot copy these
balances. Imported transfer receipts must be consumed exactly once: this machine
models the resulting authorized transition, not an implementation of the receipt
protocol. -/
inductive Step : Ledger → Ledger → Prop
  | allocate (s : Ledger) (q : Nat) (h : q ≤ s.free) :
      Step s { s with free := s.free - q, delegated := s.delegated + q }
  | beginTransfer (s : Ledger) (q : Nat) (h : q ≤ s.delegated) :
      Step s { s with delegated := s.delegated - q, inTransit := s.inTransit + q }
  | completeTransfer (s : Ledger) (q : Nat) (h : q ≤ s.inTransit) :
      Step s { s with inTransit := s.inTransit - q, delegated := s.delegated + q }
  | settle (s : Ledger) (q : Nat) (h : q ≤ s.delegated) :
      Step s { s with delegated := s.delegated - q, spent := s.spent + q }
  | surrender (s : Ledger) (q : Nat) (h : q ≤ s.delegated) :
      Step s { s with delegated := s.delegated - q, free := s.free + q }
  | recoveredTransfer (s : Ledger) (q : Nat) (h : q ≤ s.inTransit) :
      Step s { s with inTransit := s.inTransit - q, free := s.free + q }
  | guestClone (s : Ledger) : Step s s
  | guestRollback (s : Ledger) : Step s s
  | requestRevocation (s : Ledger) : Step s s

theorem step_conserves {s t : Ledger} (h : Step s t) :
    t.total = s.total := by
  cases h <;> simp only [Ledger.total] <;> omega

theorem step_spent_monotone {s t : Ledger} (h : Step s t) :
    s.spent ≤ t.spent := by
  cases h <;> simp <;> omega

inductive Reachable (budget : Nat) : Ledger → Prop
  | init : Reachable budget (initial budget)
  | next {s t : Ledger} : Reachable budget s → Step s t → Reachable budget t

theorem reachable_conserves {budget : Nat} {s : Ledger}
    (h : Reachable budget s) : s.total = budget := by
  induction h with
  | init => simp [initial, Ledger.total]
  | next _ hs ih => exact (step_conserves hs).trans ih

theorem reachable_spent_le_budget {budget : Nat} {s : Ledger}
    (h : Reachable budget s) : s.spent ≤ budget := by
  have hc := reachable_conserves h
  unfold Ledger.total at hc
  omega

theorem reachable_free_plus_liabilities {budget : Nat} {s : Ledger}
    (h : Reachable budget s) :
    s.free + (s.delegated + s.inTransit) + s.spent = budget := by
  have hc := reachable_conserves h
  unfold Ledger.total at hc
  omega

/-! ## One-shot redemption at a non-rollbackable owner -/

/-- `used id` is authoritative spent-token state, never part of a guest snapshot.
The operation is atomic. A copied credential still addresses this same state. -/
def redeem (used : Nat → Bool) (id : Nat) : (Nat → Bool) × Nat :=
  if used id then (used, 0)
  else ((fun j => if j = id then true else used j), 1)

theorem redeem_marks_used (used : Nat → Bool) (id : Nat) :
    (redeem used id).1 id = true := by
  unfold redeem
  split <;> simp_all

theorem redeem_already_used (used : Nat → Bool) (id : Nat)
    (h : used id = true) : redeem used id = (used, 0) := by
  simp only [redeem, h, if_true]

theorem repeated_redemption_no_effect (used : Nat → Bool) (id : Nat) :
    (redeem (redeem used id).1 id).2 = 0 := by
  rw [redeem_already_used _ _ (redeem_marks_used used id)]

theorem repeated_redemption_same_state (used : Nat → Bool) (id : Nat) :
    (redeem (redeem used id).1 id).1 = (redeem used id).1 := by
  rw [redeem_already_used _ _ (redeem_marks_used used id)]

theorem redemption_other_id_unchanged (used : Nat → Bool) (id j : Nat)
    (h : j ≠ id) : (redeem used id).1 j = used j := by
  unfold redeem
  split <;> simp_all

/-- Number of newly accepted redemptions of `target`, among an arbitrary
serialized sequence of redemptions of any identifiers. -/
def acceptedFor (target : Nat) (used : Nat → Bool) : List Nat → Nat
  | [] => 0
  | id :: rest =>
      (if id = target then (redeem used id).2 else 0) +
      acceptedFor target (redeem used id).1 rest

theorem acceptedFor_at_most_once (target : Nat) (used : Nat → Bool)
    (attempts : List Nat) :
    acceptedFor target used attempts ≤ if used target then 0 else 1 := by
  induction attempts generalizing used with
  | nil => simp [acceptedFor]
  | cons id rest ih =>
      have hr := ih (redeem used id).1
      by_cases heq : id = target
      · subst id
        have hm := redeem_marks_used used target
        simp only [hm, if_true] at hr
        have hz : acceptedFor target (redeem used target).1 rest = 0 :=
          Nat.eq_zero_of_le_zero hr
        simp only [acceptedFor, hz, Nat.add_zero]
        cases hu : used target <;> simp [redeem, hu]
      · have hu := redemption_other_id_unchanged used id target (Ne.symm heq)
        simp only [hu] at hr
        simpa only [acceptedFor, heq, if_false, Nat.zero_add] using hr

/-! ## Exact safe regrant when unresolved exposure is independently attainable

`possible u` describes the additional old-authority liability that could still
be charged. The theorem needs BOTH an upper bound AND attainability of the bound.
The formula `spent + u + grant` assumes this liability can coexist with spending
all of the proposed new grant. That independence is a semantic premise, not a
consequence of arithmetic. -/

def SafeRegrant (possible : Nat → Prop) (spent grant budget : Nat) : Prop :=
  ∀ u, possible u → spent + u + grant ≤ budget

theorem safe_regrant_iff (possible : Nat → Prop)
    (spent grant budget upper : Nat)
    (bounded : ∀ u, possible u → u ≤ upper)
    (attained : possible upper) :
    SafeRegrant possible spent grant budget ↔ spent + upper + grant ≤ budget := by
  constructor
  · intro h
    exact h upper attained
  · intro h u hu
    have hbound := bounded u hu
    omega

theorem maximal_safe_regrant (spent upper budget : Nat)
    (feasible : spent + upper ≤ budget) :
    spent + upper + (budget - (spent + upper)) = budget := by
  omega

theorem regrant_above_slack_unsafe (spent upper budget grant : Nat)
    (feasible : spent + upper ≤ budget)
    (tooMuch : budget - (spent + upper) < grant) :
    budget < spent + upper + grant := by
  omega

/-- If the uncertainty set only shrinks, a previously safe grant stays safe.
This does not license increasing the grant without recomputing the bound. -/
theorem information_refinement_preserves_safety
    (before after : Nat → Prop) (spent grant budget : Nat)
    (refines : ∀ u, after u → before u)
    (safe : SafeRegrant before spent grant budget) :
    SafeRegrant after spent grant budget := by
  intro u hu
  exact safe u (refines u hu)

/-- Uncertainty expansion can only decrease the family of safe grants. -/
theorem uncertainty_expansion_restricts_grants
    (small large : Nat → Prop) (spent grant budget : Nat)
    (expands : ∀ u, small u → large u)
    (safe : SafeRegrant large spent grant budget) :
    SafeRegrant small spent grant budget := by
  exact information_refinement_preserves_safety large small spent grant budget expands safe

end ProofBox

#print axioms ProofBox.step_conserves
#print axioms ProofBox.reachable_spent_le_budget
#print axioms ProofBox.acceptedFor_at_most_once
#print axioms ProofBox.safe_regrant_iff
#print axioms ProofBox.maximal_safe_regrant
