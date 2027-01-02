import Sharing.Copy.CopyProfile

/-! # A common-neighbor bound with side information

A and B can each recover the secret S with X. The pair AB and the pair
CX must both be private. We bound the saving 2 H(S) − H(X) by four
conditional mutual information terms on the old triple ABC. An arbitrary
additional set Q is included in every observation.

The one auxiliary variable is an independent redraw of C given ABQ.
Only S's entropy and four original access equalities enter the proof.
-/

namespace CsirmazAudit.ObservationLaw
open Finset
noncomputable section

variable {P : Type} [DecidableEq P] {D : ObservationLaw P} {J : Finset P → ℝ}
  {T : Finset P} {c : P}

/-- Conditional mutual information of two coordinates given the team Q. -/
def cmi (D : ObservationLaw P) (a b : P) (Q : Finset P) : ℝ :=
  D.profile (insert a Q) + D.profile (insert b Q) -
    D.profile (insert a (insert b Q)) - D.profile Q

theorem diminishing (D : ObservationLaw P) (p : P) {U V : Finset P} (sub : U ⊆ V) :
    D.profile (insert p V) - D.profile V ≤ D.profile (insert p U) - D.profile U := by
  have k := D.profile_submod (insert p U) V
  rw [insert_union, union_eq_right.mpr sub] at k
  have l := D.profile_mono (subset_inter (subset_insert p U) sub)
  linarith

theorem CopyProfile.diminishing (r : CopyProfile D T c J) (p : P)
    {U V : Finset P} (sub : U ⊆ V) :
    J (insert p V) - J V ≤ J (insert p U) - J U := by
  have k := r.submod (insert p U) V
  rw [insert_union, union_eq_right.mpr sub] at k
  have l := r.mono (subset_inter (subset_insert p U) sub)
  linarith

variable (D) (Q : Finset P) (a b c x s : P)

/-- Conditional on C, how much more can the copy R learn from AB?
The three terms are all zero for a triple with a deterministic common part
and otherwise independent coordinates given that part. -/
theorem copy_loss (r : CopyProfile D (insert a (insert b Q)) c J) :
    J (insert c Q) - D.profile (insert c Q) -
        (D.profile (insert c (insert a (insert b Q))) - D.profile (insert a (insert b Q))) ≤
      D.cmi a b (insert c Q) + D.cmi a c (insert b Q) + D.cmi b c (insert a Q) := by
  have ra := r.same (insert_subset_insert a (subset_insert b Q))
  have rb := r.same (subset_insert a (insert b Q))
  have rab := r.fresh (subset_insert c (insert a (insert b Q)))
  have rac := r.diminish (subset_insert c (insert a Q))
  have rbc := r.diminish (subset_insert c (insert b Q))
  have step := r.diminishing a (subset_insert b (insert c Q))
  unfold cmi
  simp only [insert_comm] at *
  linarith only [ra, rb, rab, rac, rbc, step]

/-- The conditioning set Q is arbitrary, and the bound needs no assumption
of linearity, uniformity, or independence between the participants. -/
theorem side_information (u : ℝ)
    (hab : D.profile (insert s (insert a (insert b Q))) = D.profile (insert a (insert b Q)) + u)
    (hcx : D.profile (insert s (insert c (insert x Q))) = D.profile (insert c (insert x Q)) + u)
    (hax : D.profile (insert s (insert a (insert x Q))) = D.profile (insert a (insert x Q)))
    (hbx : D.profile (insert s (insert b (insert x Q))) = D.profile (insert b (insert x Q))) :
    2 * u - D.profile {x} ≤
      2 * D.cmi a b (insert c Q) + D.cmi a c (insert b Q) + D.cmi b c (insert a Q) := by
  obtain ⟨J, r⟩ := D.exists_copy (insert a (insert b Q)) c
  let w := D.profile (insert c (insert a (insert b Q))) - D.profile (insert a (insert b Q))
  let loss := J (insert c Q) - D.profile (insert c Q) - w
  have sub : insert a (insert b Q) ⊆ insert s (insert a (insert b (insert c (insert x Q)))) :=
    (insert_subset_insert a (insert_subset_insert b
      ((subset_insert x Q).trans (subset_insert c _)))).trans (subset_insert s _)
  -- Learning the copy with X costs at most 'loss' units of privacy.
  have privateX : u - loss ≤ J (insert s (insert x Q)) - J (insert x Q) := by
    have low := r.fresh sub
    have top := r.diminish (subset_insert x (insert c Q))
    have more := r.diminishing s (subset_insert c (insert x Q))
    have drop := r.diminish (insert_subset_insert s
      ((subset_insert b (insert c (insert x Q))).trans (subset_insert a _)))
    unfold loss w
    simp only [insert_comm] at *
    linarith only [low, top, more, drop, hcx]
  -- Given X and the copy, A and B still agree on every remaining bit of S.
  have shared : J (insert s (insert x Q)) + J (insert x (insert a (insert b Q))) ≤
      J (insert x (insert a Q)) + J (insert x (insert b Q)) := by
    have join := r.diminishing a (subset_insert b (insert s (insert x Q)))
    have ax := r.diminish (subset_insert s (insert a (insert x Q)))
    have bx := r.diminish (subset_insert s (insert b (insert x Q)))
    have keep := r.mono (subset_insert s (insert a (insert b (insert x Q))))
    simp only [insert_comm] at *
    linarith only [join, ax, bx, keep, hax, hbx]
  -- AB and the copy reveal nothing. Adding X must still supply u units.
  have needed : J (insert a (insert b Q)) + u ≤ J (insert x (insert a (insert b Q))) := by
    have la := r.fresh (Subset.refl _)
    have lb := r.fresh (subset_insert s (insert a (insert b Q)))
    have lc := r.mono (subset_insert x (insert s (insert a (insert b Q))))
    have ld := r.diminishing s (insert_subset_insert a (subset_insert b (insert x Q)))
    have le := r.diminish (subset_insert s (insert a (insert x Q)))
    simp only [insert_comm] at *
    linarith only [la, lb, lc, ld, le, hax, hab]
  have bound : 2 * u - D.profile {x} ≤ D.cmi a b (insert c Q) + loss := by
    have ra := r.same (insert_subset_insert a (subset_insert b Q))
    have rb := r.same (subset_insert a (insert b Q))
    have rab := r.same (Subset.refl _)
    have rq := r.same ((subset_insert b Q).trans (subset_insert a _))
    have xa := r.diminishing x (subset_insert a Q)
    have xb := r.diminishing x (subset_insert b Q)
    have xc := r.diminish (subset_insert x Q)
    have cap := D.diminishing x (empty_subset Q)
    rw [D.profile_empty, insert_empty_eq] at cap
    unfold cmi
    simp only [insert_comm] at *
    linarith only [ra, rb, rab, rq, xa, xb, xc, cap, shared, privateX, needed]
  have small : loss ≤ _ := copy_loss D Q a b c r
  linarith only [small, bound]

end
end CsirmazAudit.ObservationLaw
