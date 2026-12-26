import ShannonBase
import Mathlib.Data.ZMod.Basic

/-!
# Online policies on the cycle

Position and arrival time play different roles. A list gives the time at each position.
The dealer receives the time and a bit set of revealed edges, with 7 bits per row.
Using one joint law for every address forces identical choices on identical histories.
-/

open CsirmazAudit Finset

namespace Seven
abbrev V := Fin 7
abbrev Addr := ℕ × ℕ

def valid (p : List ℕ) := p.Perm [0, 1, 2, 3, 4, 5]

-- Cut the cycle at its last arrival. p lists the six other arrival times in cyclic order.
-- Both orientations are included. Position 6 receives the last share. The dealer
-- sees just the time and the set of incident pairs whose two endpoints have arrived.

def tour (p : List ℕ) := p ++ [6, p.headD 0]

def visible (t : ℕ) : List ℕ → ℕ
  | a :: b :: l =>
      (if max a b ≤ t then 2 ^ (7 * max a b + min a b) else 0) + visible t (b :: l)
  | _ => 0

def addr (p : List ℕ) (i : V) : Addr :=
  let t := p.getD i.val 6
  (t, visible t (tour p))

def auth (S : Finset V) : Prop :=
  (0 ∈ S ∧ 1 ∈ S) ∨ (1 ∈ S ∧ 2 ∈ S) ∨ (2 ∈ S ∧ 3 ∈ S) ∨
  (3 ∈ S ∧ 4 ∈ S) ∨ (4 ∈ S ∧ 5 ∈ S) ∨ (5 ∈ S ∧ 6 ∈ S) ∨ (6 ∈ S ∧ 0 ∈ S)
instance (S : Finset V) : Decidable (auth S) := by unfold auth; infer_instance

abbrev Policy := FiniteScheme Addr

/-- Select shares by their addresses without resampling the secret or dealer randomness. -/
def run (D : Policy) (p : List ℕ) : FiniteScheme V where
  Outcome := D.Outcome
  finiteOutcome := D.finiteOutcome
  k := D.k
  law := D.law
  secret := D.secret
  Alphabet i := D.Alphabet (addr p i)
  finiteAlphabet _ := D.finiteAlphabet _
  decidableAlphabet _ := D.decidableAlphabet _
  share i := D.share (addr p i)

/-- One policy must meet the same bound for every order, with a positive-entropy secret. -/
def feasible (t : ℝ) := ∃ D : Policy, 0 < D.secretEntropy ∧
  ∀ p, valid p → (run D p).perfect auth ∧
    ∀ i, (run D p).shareEntropy i ≤ t * D.secretEntropy

noncomputable def complexity := sInf {t : ℝ | feasible t}

noncomputable section
variable (D : Policy) (p : List ℕ)

/-- Joint entropy of the shares in a group, measured in the common probability space. -/
def H (S : Finset V) := D.observations.profile (S.image (fun i => some (addr p i)))

theorem asView (S : Finset V) :
    (run D p).observations.profile (S.image some) = H D p S := by
  rw [FiniteScheme.observation_view]
  exact D.observations.profile_reindex (fun i => some (addr p i)) S

theorem single (i : V) : H D p {i} = (run D p).shareEntropy i := by
  rw [← asView]; simp only [image_singleton, FiniteScheme.observation_share]

theorem emp : H D p ∅ = 0 := by simp [H, ObservationLaw.profile_empty]

theorem sm (A B : Finset V) :
    H D p (A ∪ B) + H D p (A ∩ B) ≤ H D p A + H D p B := by
  simp only [← asView, image_union, image_inter _ _ (Option.some_injective V)]
  exact (run D p).observations.profile_submod _ _

/-- Strict submodularity for two authorized groups whose intersection cannot recover. -/
theorem strict (good : (run D p).perfect auth) (A B : Finset V)
    (a : auth A) (b : auth B) (c : ¬auth (A ∩ B)) (u : auth (A ∪ B)) :
    H D p (A ∪ B) + (H D p (A ∩ B) + D.secretEntropy) ≤ H D p A + H D p B := by
  simp only [← asView]
  exact (run D p).access_submod good A B a b c u

theorem growth (good : (run D p).perfect auth) (A B : Finset V)
    (ab : A ⊆ B) (a : ¬auth A) (b : auth B) :
    H D p A + D.secretEntropy ≤ H D p B := by
  simp only [← asView]
  exact (run D p).access_growth good A B ab a b

end

end Seven
