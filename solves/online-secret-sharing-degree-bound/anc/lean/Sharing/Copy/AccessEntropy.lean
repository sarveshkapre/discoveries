import Sharing.Copy.CopyBound
import Sharing.Model.Policy

/-! # What a single completed order forces

The entries refer to ANY finite perfect scheme. The quantitative statements
use actual entropy, so no division by a possibly zero entropy occurs.
-/

namespace CsirmazAudit.FiniteScheme
open Finset
noncomputable section

variable {P : Type} [DecidableEq P] (D : FiniteScheme P)

/-- Joint entropy of a coalition, without the secret. -/
def jointH (U : Finset P) : ℝ := D.observations.profile (U.image some)

/-- Conditional mutual information of A and B given the old shares Q. -/
def info (a b : P) (Q : Finset P) : ℝ :=
  D.jointH (insert a Q) + D.jointH (insert b Q) - D.jointH (insert a (insert b Q)) - D.jointH Q

@[simp] theorem empty_joint : D.jointH ∅ = 0 := by
  simp [jointH, ObservationLaw.profile_empty]

@[simp] theorem single_joint (a : P) : D.jointH {a} = D.shareEntropy a := by
  simp [jointH, observation_share]

theorem increment_le (p : P) {U V : Finset P} (sub : U ⊆ V) :
    D.jointH (insert p V) - D.jointH V ≤ D.jointH (insert p U) - D.jointH U := by
  simpa only [jointH, image_insert] using
    D.observations.diminishing (some p) (image_mono some sub)

theorem increment_cap (p : P) (U : Finset P) :
    D.jointH (insert p U) - D.jointH U ≤ D.shareEntropy p := by
  simpa only [insert_empty_eq, single_joint, empty_joint, sub_zero] using
    D.increment_le p (empty_subset U)

variable {D} {auth : Finset P → Prop} {a b c x y : P} {Q : Finset P}

theorem access_profile (ok : D.perfect auth) (U : Finset P) [DecidablePred auth] :
    D.observations.profile (insert none (U.image some)) = D.jointH U +
      if auth U then 0 else D.secretEntropy := by
  exact D.access_at (auth := auth) U (ok.2.1 _) (ok.2.2 _)

/-- One extra participant conveys the entire secret after a losing set. -/
theorem need (ok : D.perfect auth) {U V : Finset P} (sub : U ⊆ V)
    (no : ¬auth U) (yes : auth V) : D.jointH U + D.secretEntropy ≤ D.jointH V := by
  classical
  have k := D.observations.profile_mono
    (insert_subset_insert (none : Option P) (image_mono some sub))
  rwa [access_profile ok, access_profile ok, if_neg no, if_pos yes, add_zero] at k

/-- Two separate extensions both have to supply the secret. -/
theorem shared (ok : D.perfect auth) (no : ¬auth Q)
    (left : auth (insert a Q)) (right : auth (insert b Q)) :
    D.secretEntropy ≤ D.info a b Q := by
  classical
  have k := D.observations.diminishing (some a)
    (insert_subset_insert none (image_mono some (subset_insert b Q)))
  have l := D.observations.profile_mono
    (subset_insert (none : Option P) ((insert a (insert b Q)).image some))
  rw [access_profile ok, if_pos right, access_profile ok, if_neg no] at k
  have la := access_profile ok (insert a Q)
  rw [if_pos left] at la
  unfold info
  unfold jointH at *
  simp only [image_insert, insert_comm] at k la l ⊢
  linarith only [k, la, l]

/-- The ordinary common-neighbor inequality. The earlier coalition QAB
itself is required to be private. -/
theorem common_neighbor (ok : D.perfect auth)
    (no : ¬auth (insert a (insert b Q))) (nx : ¬auth (insert x Q))
    (ax : auth (insert a (insert x Q))) (bx : auth (insert b (insert x Q)))
    (total : auth (insert x (insert a (insert b Q)))) :
    2 * D.secretEntropy - D.shareEntropy x ≤ D.info a b Q := by
  have one := shared ok nx ax bx
  have two := need ok (subset_insert _ _) no total
  have l := D.increment_cap x Q
  have m := D.increment_le x (subset_insert a Q)
  have r := D.increment_le x (subset_insert b Q)
  unfold info at *
  simp only [insert_comm] at *
  linarith only [one, two, l, m, r]

/-- A different common-neighbor inequality. QAB and QCX are private but
QABC is allowed to qualify. This is the place where the copy is needed. -/
theorem hidden_triple (ok : D.perfect auth)
    (no : ¬auth (insert a (insert b Q))) (nx : ¬auth (insert c (insert x Q)))
    (ax : auth (insert a (insert x Q))) (bx : auth (insert b (insert x Q))) :
    2 * D.secretEntropy - D.shareEntropy x ≤
      2 * D.info a b (insert c Q) + D.info a c (insert b Q) + D.info b c (insert a Q) := by
  classical
  have ab := access_profile ok (insert a (insert b Q))
  have cx := access_profile ok (insert c (insert x Q))
  have la := access_profile ok (insert a (insert x Q))
  have lb := access_profile ok (insert b (insert x Q))
  rw [if_neg no] at ab
  rw [if_neg nx] at cx
  rw [if_pos ax, add_zero] at la
  rw [if_pos bx, add_zero] at lb
  unfold jointH at ab cx la lb
  simp only [image_insert] at ab cx la lb
  simpa only [info, jointH, image_insert, ObservationLaw.cmi, observation_share] using
    D.observations.side_information (Q.image some) (some a) (some b) (some c)
      (some x) none D.secretEntropy ab cx la lb

end
end CsirmazAudit.FiniteScheme
