module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

namespace NestedCut

open MeasureTheory Finset

/-- A binary response to three neighboring integer labels. -/
abbrev Rule := ℕ → ℕ → ℕ → Bool

/-- Letter groups have lengths l, m, l. The inner rule is used exactly
on the cube where all three letters belong to the middle group. -/
def layer (l m : ℕ) (f : Rule) : Rule := fun x y z =>
  if l+m ≤ y then decide (x < l+m ∨ z < l+m)
  else if l+m ≤ x ∨ l+m ≤ z then false
  else if y < l then decide (x ≤ y ∨ z < y)
  else if x < l ∨ z < l then true
  else f (x-l) (y-l) (z-l)

/-- Three times the change in the cut count caused by a centered layer. -/
def gain3 (l m : ℤ) : ℤ :=
  6*(l+m)*l*((l+m+l)^2+l^2+m^2) +
  3*(l+m)*(l+m+l)*((l+m)^2-m^2) - m*(3*(l+m)*l*l - 2*l*(l*l-1))

/-- Alphabet size of nested centered layers. -/
def size : List ℕ → ℕ
  | [] => 0
  | l :: ls => 2*l + size ls

/-- Three times the cut count obtained by summing centered layer contributions. -/
def evaluate3 : List ℕ → ℤ
  | [] => 0
  | l :: ls => gain3 l (size ls) + evaluate3 ls

/-- Indicator of a directed transition from one to zero. -/
def oneZero (a b : Bool) : ℤ := if a = true ∧ b = false then 1 else 0

/-- Index of the equal-width bin of a real input. -/
def binOf (q : ℕ) (x : ℝ) : ℕ := ⌊x * q⌋₊

/-- A binary local rule on three real inputs. -/
abbrev RealRule := ℝ → ℝ → ℝ → Bool

/-- Apply the integer rule to equal-width bins of the inputs. -/
def liftRule (f : Rule) (q : ℕ) : RealRule :=
  fun x y z => f (binOf q x) (binOf q y) (binOf q z)

/-- Borel measurability of the joint response. -/
def BorelRule (F : RealRule) : Prop :=
  Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)

/-- Directed transition probability on four independent uniform inputs. -/
def prob (F : RealRule) : ℝ :=
  ∫ w in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    (oneZero (F w x y) (F x y z) : ℝ)

/-- Supremum of the directed transition probability over Borel rules. -/
def lambda3 : ℝ := sSup {v : ℝ | ∃ F : RealRule, BorelRule F ∧ prob F = v}

/-- Cubic for the centered optimum, declared in the same order as in Envelope. -/
def rootPoly (r : ℝ) := 3*r^3 + 3*r^2 + 3*r - 1

/-- Undirected cut rates for nonempty centered constructions. -/
def rates : Set ℝ := {x | ∃ ls : List ℕ, 0 < size ls ∧
    x = (evaluate3 ls:ℝ) / (3 * (size ls:ℝ)^4)}

/-- Best centered cut rate as a supremum. -/
def bestNested : ℝ := sSup rates

/-- A cubic root gives the optimal rate within the centered family and a lower bound for the unrestricted supremum. -/
theorem algebraic_bound :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 3*r^3 + 3*r^2 + 3*r = 1 ∧
    bestNested = (37-9*r^2)/48 ∧ (37-9*r^2)/48 ≤ 2*lambda3 := by
  sorry

end NestedCut

namespace NestedCut.Unequal

open MeasureTheory Finset

/-- Invert both output labels of a rule. -/
def flip (f : Rule) : Rule := fun x y z => !(f x y z)

/-- Add the two outer widths at each step. -/
def width : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => p.1 + width ps + p.2

/-- Construct the rule from the outside inward, inverting the inner response at each step. -/
def assemble : List (ℕ × ℕ) → Rule
  | [] => fun _ _ _ => false
  | p :: ps => layer p.1 (width ps) (flip (assemble ps))

/-- Explicit list of pairs for the 24-bit rule. -/
def widths24 : List (ℕ × ℕ) :=
  [(5786189,6252645),(1297502,1914243),(418036,616741),(134685,198705),
   (43393,64020),(13981,20626),(4504,6646),(1451,2141),(468,690),
   (151,222),(48,72),(16,23),(5,7),(2,2),(0,1),(1,0)]

/-- A Borel rule using 24 random bits per vertex. -/
def flipped24 : RealRule := liftRule (assemble widths24) (2^24)

/-- The 24-bit rule has the exact stated rational cut probability. -/
theorem flipped_probability :
    2 * prob flipped24 = 30060813394557476480069080049/39614081257132168796771975168 := by
  sorry

/-- This asymmetric rule beats the centered supremum and cuts more than 0.758841614915536 in expectation. -/
theorem flipped_bound :
    BorelRule flipped24 ∧ 2 * prob flipped24 ≤ 2 * lambda3 ∧
    bestNested < 2 * prob flipped24 ∧ (758841614915536:ℝ)/10^15 < 2 * prob flipped24 := by
  sorry

end NestedCut.Unequal
