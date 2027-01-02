import Sharing.Copy.AccessEntropy

/-! # The middle-edge cost with arbitrary side information

In a history with the side information Q already present, require the
old pair AB, the two arms AX and BY, and the three private teams in the
statement. We do not require an induced path in the original family.
-/

namespace CsirmazAudit.FiniteScheme
open Finset
noncomputable section
variable {P : Type} [DecidableEq P] {D : FiniteScheme P}
  {a b x y : P} {Q : Finset P} {auth : Finset P → Prop}

/-- First reveal X, then Y. Each costs one unit, and after both have been
revealed AB still has to supply the secret. -/
theorem middle_pair (ok : D.perfect auth)
    (na : ¬auth (insert a Q)) (nbx : ¬auth (insert b (insert x Q)))
    (nxy : ¬auth (insert x (insert y Q)))
    (ba : auth (insert b (insert a Q))) (xa : auth (insert x (insert a Q)))
    (abx : auth (insert a (insert b (insert x Q))))
    (ybx : auth (insert y (insert b (insert x Q))))
    (all : auth (insert a (insert b (insert x (insert y Q))))) :
    3 * D.secretEntropy ≤ D.jointH (insert a (insert b Q)) - D.jointH Q := by
  have first := shared ok na ba xa
  have second := shared ok nbx abx ybx
  have last := need ok ((subset_insert b _).trans (subset_insert a _)) nxy all
  have l := D.increment_le x (subset_insert a Q)
  have r := D.increment_le y (subset_insert b (insert x Q))
  unfold info at first second
  simp only [insert_comm] at *
  linarith only [first, second, last, l, r]

end
end CsirmazAudit.FiniteScheme
