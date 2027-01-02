import Sharing.Model.Families

/-! # The finite perfect policy

A common policy is a finite law on the secret and report-indexed shares.
The alphabet can depend on the public report. It is never enlarged by
carrying a private copy of that report.
-/
namespace Hyper
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n]
open CsirmazAudit

abbrev Report (n : ℕ) := Family n × Fin n
def report (T : Family n) (v : Fin n) : Report n := (past T v,v)

/-- A report and one common source of randomness determine the packet. -/
abbrev Policy (n : ℕ) := FiniteScheme (Report n)

/-- The scheme seen on one fixed history. -/
def run (D : Policy n) (T : Family n) : FiniteScheme (Fin n) where
  Outcome := D.Outcome
  finiteOutcome := D.finiteOutcome
  k := D.k
  law := D.law
  secret := D.secret
  Alphabet v := D.Alphabet (report T v)
  finiteAlphabet _ := D.finiteAlphabet _
  decidableAlphabet _ := D.decidableAlphabet _
  share v := D.share (report T v)

/-- This quantifier order disallows choosing the policy after learning the family. -/
def universal (n d : ℕ) [NeZero n] (c : ℝ) : Prop :=
  ∃ D : Policy n, 0 < D.secretEntropy ∧ ∀ T : Family n, Valid T d →
    (run D T).perfect (wins T) ∧
      ∀ v, (run D T).shareEntropy v ≤ c * D.secretEntropy

end
end Hyper
