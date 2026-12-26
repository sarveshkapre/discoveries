module

public import Mathlib

@[expose] public section

namespace WeakPrivacy

open scoped BigOperators Classical

universe u v
variable {n : ℕ} {Share : Fin n → Type u}

abbrev Row (Share : Fin n → Type u) := (i : Fin n) → Share i
abbrev View (Share : Fin n → Type u) (A : Finset (Fin n)) := (i : A) → Share i

def project (A : Finset (Fin n)) (r : Row Share) : View Share A := fun i => r i

structure Dealer (Share : Fin n → Type u) (Coin : Bool → Type v) [∀ b, Fintype (Coin b)] where
  deal : (b : Bool) → Coin b → Row Share
  weight : (b : Bool) → Coin b → ℝ
  positive : ∀ b c, 0 < weight b c
  normalized : ∀ b, ∑ c, weight b c = 1

namespace Dealer
variable {Coin : Bool → Type v} [∀ b, Fintype (Coin b)]
variable (D : Dealer Share Coin)

/-- Probability of seeing exactly x when only the participants in A reveal shares. -/
noncomputable def mass (A : Finset (Fin n)) (b : Bool) (x : View Share A) : ℝ :=
  ∑ c, if project A (D.deal b c) = x then D.weight b c else 0

/-- Perfect correctness quantifies over every dealer outcome, as in Definition 2.2. -/
def Decodes (A : Finset (Fin n)) : Prop :=
  ∃ read : View Share A → Bool, ∀ b c, read (project A (D.deal b c)) = b

def PrivateAt (k : ℕ) (p : ℝ) : Prop :=
  ∀ (A : Finset (Fin n)), A.card < k →
    ∀ (a b : Bool) (x : View Share A), p * D.mass A b x ≤ D.mass A a x

/-- The paper's two requirements with one p for the entire scheme. -/
def WeakThreshold (k : ℕ) : Prop :=
  (∀ A : Finset (Fin n), k ≤ A.card → D.Decodes A) ∧
  ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ D.PrivateAt k p

end Dealer

end WeakPrivacy

namespace AICR0075

open Filter WeakPrivacy

/-- The question on p. 7 of Beimel, Ishai, Kushilevitz and Li.
A single sublogarithmic function bounds the log alphabet size of every party.
The two dealer conditions in Definition 2.2 are bundled in WeakThreshold. -/
def SublogThresholdSharing : Prop :=
  ∃ size : ℕ → ℝ,
    Tendsto (fun n : ℕ => size n / Real.logb 2 (n : ℝ)) atTop (nhds 0) ∧
    ∀ n : ℕ, 2 ≤ n →
      ∃ (Share : Fin n → Type) (alphabets : ∀ i, Fintype (Share i))
        (Coin : Bool → Type) (coins : ∀ b, Fintype (Coin b)),
        letI := coins
        ∃ D : Dealer Share Coin, D.WeakThreshold (n - 1) ∧
          ∀ i : Fin n, Real.logb 2 (@Fintype.card (Share i) (alphabets i) : ℝ) ≤ size n

/-- A weak threshold n−1 scheme exists for all n at least two with sublogarithmic log alphabet size. -/
theorem sublogThresholdSharing : SublogThresholdSharing := by
  sorry

end AICR0075
