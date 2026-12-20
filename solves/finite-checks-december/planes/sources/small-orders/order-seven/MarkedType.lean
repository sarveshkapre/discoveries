import Std.Tactic

/- Finite pattern counts for all columns seen by a repeated residual row type.
   One predicted center is marked. Other center false positives may be charged per copy. -/
namespace PlaneApproximation.MarkedType

namespace Pair

inductive Pattern where
  | none | a | b | ab
  deriving DecidableEq

/-- Counts of retained and omitted columns, and one distinguished center column. -/
def full (kept omitted : Pattern → Nat) (center p : Pattern) : Nat :=
  kept p + omitted p + (if center = p then 1 else 0)

def scoreA (n : Pattern → Nat) : Int :=
  ((n .a : Int) + (n .ab : Int)) - ((n .none : Int) + (n .b : Int))

def missA : Pattern → Int
  | .none | .b => 1
  | _ => 0

def scoreB (n : Pattern → Nat) : Int :=
  ((n .b : Int) + (n .ab : Int)) - ((n .none : Int) + (n .a : Int))

def missB : Pattern → Int
  | .none | .a => 1
  | _ => 0

/-- Keeping at most one physical row preserves the net residual score. -/
theorem representative (kept omitted : Pattern → Nat) (center : Pattern)
    (extraA extraB : Nat)
    (positiveA : 0 < scoreA (full kept omitted center))
    (positiveB : 0 < scoreB (full kept omitted center))
    (linearAB : full kept omitted center .ab ≤ 1) :
    let a := scoreA kept - missA center - extraA
    let b := scoreB kept - missB center - extraB
    a + b ≤ max 0 (max a b) := by
  dsimp only
  have small : (scoreA kept - missA center - extraA) + (scoreB kept - missB center - extraB) ≤ 1 := by
    cases center <;> simp [full, scoreA, scoreB, missA, missB] at * <;> omega
  omega

end Pair

namespace Triple

inductive Pattern where
  | none | a | b | ab | c | ac | bc | abc
  deriving DecidableEq

/-- Counts of retained and omitted columns, and one distinguished center column. -/
def full (kept omitted : Pattern → Nat) (center p : Pattern) : Nat :=
  kept p + omitted p + (if center = p then 1 else 0)

def scoreA (n : Pattern → Nat) : Int :=
  ((n .a : Int) + (n .ab : Int) + (n .ac : Int) + (n .abc : Int)) - ((n .none : Int) + (n .b : Int) + (n .c : Int) + (n .bc : Int))

def missA : Pattern → Int
  | .none | .b | .c | .bc => 1
  | _ => 0

def scoreB (n : Pattern → Nat) : Int :=
  ((n .b : Int) + (n .ab : Int) + (n .bc : Int) + (n .abc : Int)) - ((n .none : Int) + (n .a : Int) + (n .c : Int) + (n .ac : Int))

def missB : Pattern → Int
  | .none | .a | .c | .ac => 1
  | _ => 0

def scoreC (n : Pattern → Nat) : Int :=
  ((n .c : Int) + (n .ac : Int) + (n .bc : Int) + (n .abc : Int)) - ((n .none : Int) + (n .a : Int) + (n .b : Int) + (n .ab : Int))

def missC : Pattern → Int
  | .none | .a | .b | .ab => 1
  | _ => 0

/-- Keeping at most one physical row preserves the net residual score. -/
theorem representative (kept omitted : Pattern → Nat) (center : Pattern)
    (extraA extraB extraC : Nat)
    (positiveA : 0 < scoreA (full kept omitted center))
    (positiveB : 0 < scoreB (full kept omitted center))
    (positiveC : 0 < scoreC (full kept omitted center))
    (linearAB : full kept omitted center .ab + full kept omitted center .abc ≤ 1)
    (linearAC : full kept omitted center .ac + full kept omitted center .abc ≤ 1)
    (linearBC : full kept omitted center .bc + full kept omitted center .abc ≤ 1) :
    let a := scoreA kept - missA center - extraA
    let b := scoreB kept - missB center - extraB
    let c := scoreC kept - missC center - extraC
    a + b + c ≤ max 0 (max a (max b c)) := by
  dsimp only
  have small : (scoreA kept - missA center - extraA) + (scoreB kept - missB center - extraB) + (scoreC kept - missC center - extraC) ≤ 1 := by
    cases center <;> simp [full, scoreA, scoreB, scoreC, missA, missB, missC] at * <;> omega
  omega

end Triple

end PlaneApproximation.MarkedType

#print axioms PlaneApproximation.MarkedType.Pair.representative
#print axioms PlaneApproximation.MarkedType.Triple.representative
