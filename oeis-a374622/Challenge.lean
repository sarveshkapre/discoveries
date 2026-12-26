module

public import Mathlib

@[expose] public section

-- Adapted from the pinned Left to Solve statement. RegistryClaim names its proposition.

/-!
# A374622. Maximum order of a chordal ring mixed graph with diameter k

Source: https://oeis.org/A374622
Graph definition and even-diameter conjecture: https://doi.org/10.3390/sym16091135
Credit: @sarveshkapre

Use Definition 7 with the forward arc i → i+1 and the chord from an even
position i to i+c, traversable in both directions. The coordinate of the
single ring is ZMod 1. The diameter is the least uniform upper bound on
directed walk length.

The sequence starts at diameter 3. The printed generating function prepends
the two coefficients 2 and 4 before the first actual sequence value 8.
The series identity below clears the printed denominator. The leading
coefficients make no graph claim for diameters 1 or 2.
-/

namespace OMA.S_oeis_a374622

abbrev Vertex (s : ℕ) := ZMod 1 × ZMod (2*s)

def step (s : ℕ) (c : ℤ) (x : Vertex s) (chord : Bool) : Vertex s :=
  if chord then
    if x.2.val % 2 = 0 then (x.1+1,x.2+c) else (x.1-1,x.2-c)
  else (x.1,x.2+1)

def Reach (s : ℕ) (c : ℤ) : ℕ → Vertex s → Vertex s → Prop
  | 0, x, y => y = x
  | n+1, x, y => ∃ k, Reach s c n (step s c x k) y

def DiamLE (s : ℕ) (c : ℤ) (k : ℕ) : Prop :=
  ∀ x y : Vertex s, ∃ n ≤ k, Reach s c n x y

def Diameter (s : ℕ) (c : ℤ) (k : ℕ) : Prop :=
  DiamLE s c k ∧ ∀ j < k, ¬ DiamLE s c j

def orders (k : ℕ) : Set ℕ :=
  {N | ∃ s : ℕ, ∃ c : ℤ, 0 < s ∧ 0 < c ∧ c < 2*(s:ℤ) ∧ Odd c ∧
    N = 2*s ∧ Diameter s c k}

def predicted (k : ℕ) : ℕ :=
  if k % 2 = 1 then 2 * ((k + 1) / 2) ^ 2
  else if k % 4 = 0 then 2 * (k / 2) ^ 2 + 2
  else 2 * (k / 2) * (k / 2 - 1) + 4

open PowerSeries

abbrev RegistryClaim : Prop :=
    (∀ k : ℕ, 3 ≤ k → IsGreatest (orders k) (predicted k)) ∧
    (mk (fun n => (predicted (n + 1) : ℤ)) *
      ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3) ^ 2) =
    2 * (1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 - 3 * X ^ 5 +
      4 * X ^ 6 - X ^ 7 + X ^ 8))

end OMA.S_oeis_a374622

/-- For mixed chordal rings of diameter at least three, the predicted order is both attainable and maximal. A formal power series identity gives the generating function with the specified initial terms. -/
theorem OMA.solution : OMA.S_oeis_a374622.RegistryClaim := by
  sorry

namespace MixedRing

abbrev LiteralVertex (t s : ℕ) := ZMod t × ZMod (2*s)

def literalStep {t s : ℕ} (c : ℤ) (x : LiteralVertex t s) (chord : Bool) :
    LiteralVertex t s :=
  if chord then
    if x.2.val % 2 = 0 then (x.1+1,x.2+c) else (x.1-1,x.2-c)
  else (x.1,x.2+1)

def LiteralReach {t s : ℕ} (c : ℤ) : ℕ → LiteralVertex t s → LiteralVertex t s → Prop
  | 0, x, y => y = x
  | n+1, x, y => ∃ k, LiteralReach c n (literalStep c x k) y

def LiteralDiamLE (t s : ℕ) (c : ℤ) (N : ℕ) : Prop :=
  ∀ x y : LiteralVertex t s, ∃ n ≤ N, LiteralReach c n x y

def LiteralDiameter (t s : ℕ) (c : ℤ) (N : ℕ) : Prop :=
  LiteralDiamLE t s c N ∧ ∀ M < N, ¬ LiteralDiamLE t s c M

def multiOrders (k : ℕ) : Set ℕ :=
  {N | ∃ t s : ℕ, ∃ c : ℤ, 0 < t ∧ 0 < s ∧ 1 < c ∧ Odd c ∧
    N = 2*(t*s) ∧ LiteralDiameter t s c k}

/-- For odd r, the greatest order of a mixed chordal multiring of diameter 2r is 2(r² + 1). -/
theorem multi_exact_odd_radius (r : ℕ) (hodd : r%2=1) :
    IsGreatest (multiOrders (2*r)) (2*(r^2+1)) := by
  sorry

end MixedRing
