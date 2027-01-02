import Sharing.Copy.AccessEntropy

/-! # The cost of one possible star

Given the center, each leaf recovers the same secret. This accounts
for d − 1 units of dependence among the d leaves.
-/
namespace StarPrefix
open Finset CsirmazAudit
noncomputable section
variable {P : Type} [DecidableEq P] {D : FiniteScheme P}
  {B U Q L : Finset P} {d : ℕ} {t : ℝ}

/-- Entropy added by the set L to an observation Q. -/
def gain (D : FiniteScheme P) (L Q : Finset P) : ℝ :=
  D.jointH (L ∪ Q) - D.jointH Q

def inc (D : FiniteScheme P) (a : P) (Q : Finset P) : ℝ :=
  D.jointH (insert a Q) - D.jointH Q

theorem chain {a : P} : gain D (insert a L) Q = gain D L Q + inc D a (L ∪ Q) := by
  unfold gain inc
  rw [insert_union]
  ring

theorem total_le (D : FiniteScheme P) (L Q : Finset P) :
    gain D L Q ≤ ∑ a ∈ L, inc D a Q := by
  induction L using Finset.induction_on with
  | empty => simp [gain]
  | @insert a L ha ih =>
    rw [chain,sum_insert ha,add_comm (inc _ _ _)]
    exact add_le_add ih (D.increment_le _ subset_union_right)

/-- With one leaf kept aside, every subsequent leaf costs a unit. -/
theorem given_center {auth : Finset P → Prop} (ok : D.perfect auth)
    (privateQ : ¬auth Q) (leaf : ∀ a ∈ L, auth (insert a Q)) :
    gain D L Q + #L * D.secretEntropy ≤ (∑ a ∈ L, inc D a Q) + D.secretEntropy := by
  induction L using Finset.induction_on with
  | empty =>
    simp only [gain,empty_union,sub_self,card_empty,Nat.cast_zero,zero_mul,sum_empty,zero_add]
    exact entropy_nonnegative (pushLaw D.secret D.law)
  | @insert a L ha ih =>
    have yes := leaf a (mem_insert_self _ _)
    rw [chain,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,sum_insert ha]
    rcases L.eq_empty_or_nonempty with rfl|⟨b,hb⟩
    · simp [gain]
    have less := D.increment_le a (insert_subset (mem_union_left Q hb) (subset_union_right (s₁:=L)))
    have both := FiniteScheme.shared ok privateQ yes (leaf b (mem_insert_of_mem hb))
    specialize ih (fun k hk ↦ leaf k (mem_insert_of_mem hk))
    unfold inc FiniteScheme.info at *
    linarith

theorem charge {auth : Finset P → Prop} (ok : D.perfect auth) {x : P}
    (old : ¬auth (L ∪ Q)) (out : ¬auth (insert x Q))
    (one : ∀ a ∈ L, auth (insert a (insert x Q))) (full : auth (insert x (L ∪ Q))) :
    gain D L Q + #L * D.secretEntropy ≤ (∑ a ∈ L, inc D a Q) + D.shareEntropy x := by
  have key := FiniteScheme.need ok (subset_insert _ _) old full
  have low := given_center ok out one
  have sub : (∑ a ∈ L, inc D a (insert x Q)) ≤ ∑ a ∈ L, inc D a Q :=
    sum_le_sum fun a _ ↦ D.increment_le a (subset_insert _ _)
  have top := D.increment_cap x Q
  unfold gain at *
  rw [union_insert] at low
  linarith

end
end StarPrefix
