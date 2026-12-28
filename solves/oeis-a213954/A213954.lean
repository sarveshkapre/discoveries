import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gribble's complete paths in a three-wide strip

Scan the three-bit column masks from left to right. Distinguish one endpoint.
For start counts, the other endpoint must be blocked. For end counts, the
distinguished one must be blocked. Only that endpoint is tested for extension.
-/

namespace Gribble

/-- Two consecutive columns and four small pieces of bookkeeping.
`safe` records the rows in the left column that cannot extend a stop here.
`need` asks us to block a right move from the previous stop.
`sealed` prevents restarting after a gap, and `other` counts unmarked endpoints. -/
structure Cut where
  left : ℕ
  here : ℕ
  safe : ℕ
  need : ℕ
  sealed : Bool
  other : ℕ
  deriving DecidableEq, Repr

private def bits : List ℕ := [1, 2, 4]

def near (a : ℕ) : ℕ := ((2 * a) ||| (a / 2)) &&& 7

def has (a y : ℕ) : Bool := a &&& y != 0

def pop (a : ℕ) : ℕ := (bits.filter (has a)).length

def degree (s : Cut) (b y : ℕ) : ℕ :=
  (has s.left y).toNat + (has b y).toNat + pop (near y &&& s.here)

/-- The distinguished bit is zero in ordinary columns. The next column
is guessed even at the last step, where acceptance will force it to zero. -/
def tryColumn (byEnd : Bool) (s : Cut) (mark b : ℕ) : Option Cut := do
  let a := s.here
  guard (b == 0 || (!s.sealed && (a == 0 || has a b)))
  guard (s.need == 0 || has (a ||| near a ||| b) s.need)
  let cells := bits.filter (has a)
  guard (cells.all fun y => degree s b y == 1 || degree s b y == 2)
  let ones := (cells.filter fun y => degree s b y == 1).sum
  guard (mark == 0 || has ones mark)
  let rest := ones ^^^ mark
  let count := s.other + pop rest
  guard (count ≤ 1)
  -- The terminal endpoint has to be blocked on the left, vertically
  -- and on the right. Defer the last test until we see one more column.
  let stop := if byEnd then mark else rest
  guard (stop == 0 || has s.safe stop)
  guard (bits.all fun z => !has (near stop) z || has (a ||| b ||| s.left) z ||
    has (near z) (a ^^^ stop))
  return ⟨a, b, s.left ||| a ||| near a, stop, s.sealed || (a != 0 && b == 0), count⟩

def step (e : Bool) (m : ℕ) (s : Cut) : List Cut :=
  (List.range 8).filterMap (tryColumn e s m)

def initial : List Cut := (List.range 8).map fun a => ⟨0, a, 7, 0, false, 0⟩

/-- After i unmarked columns the next mask is already in the cut. -/
def before (e : Bool) : ℕ → List Cut
  | 0 => initial
  | i + 1 => (before e i).flatMap (step e 0)

def roots (e : Bool) (i m : ℕ) : List Cut := (before e i).flatMap (step e m)

def terminal (s : Cut) : ℤ := if s.here == 0 && s.other == 1 then 1 else 0

def total (v : List Cut) (f : Cut → ℤ) : ℤ := (v.map f).sum

def suffix (e : Bool) : ℕ → Cut → ℤ
  | 0, s => terminal s
  | n + 1, s => total (step e 0 s) (suffix e n)

/-- Counts with i columns before the mark and r after it. -/
def count (e : Bool) (i m r : ℕ) := total (roots e i m) (suffix e r)

/- Finite certificates. Neither minimality nor reachability is required. -/
private def startTable : List (Cut × List ℤ) := [
  (⟨0, 0, 0, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 2, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 3, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 6, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨1, 0, 3, 1, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨1, 0, 7, 1, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨1, 1, 3, 0, false, 0⟩, [0, 0, 0, 2, 6, 14, 32, 72, 158, 340, 724]),
  (⟨1, 1, 7, 0, false, 0⟩, [0, 0, 0, 2, 6, 14, 32, 72, 158, 340, 724]),
  (⟨1, 3, 3, 0, false, 0⟩, [0, 0, 1, 3, 5, 10, 23, 50, 105, 220, 463]),
  (⟨1, 3, 7, 0, false, 0⟩, [0, 0, 1, 3, 5, 10, 23, 50, 105, 220, 463]),
  (⟨1, 5, 3, 0, false, 0⟩, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨1, 5, 7, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨1, 7, 3, 0, false, 0⟩, [0, 0, 1, 1, 3, 8, 17, 36, 77, 164, 347]),
  (⟨1, 7, 7, 0, false, 0⟩, [0, 1, 1, 1, 3, 8, 17, 36, 77, 164, 347]),
  (⟨2, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨2, 2, 7, 0, false, 0⟩, [0, 0, 2, 4, 6, 14, 32, 68, 142, 298, 628]),
  (⟨2, 3, 7, 0, false, 0⟩, [0, 1, 1, 1, 4, 9, 18, 37, 78, 165, 348]),
  (⟨2, 6, 7, 0, false, 0⟩, [0, 1, 1, 1, 4, 9, 18, 37, 78, 165, 348]),
  (⟨2, 7, 7, 0, false, 0⟩, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨3, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨3, 0, 7, 1, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨3, 1, 7, 0, false, 0⟩, [0, 1, 0, 2, 6, 14, 32, 72, 158, 340, 724]),
  (⟨3, 2, 7, 0, false, 0⟩, [0, 0, 2, 4, 6, 14, 32, 68, 142, 298, 628]),
  (⟨3, 5, 7, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨3, 6, 7, 0, false, 0⟩, [0, 1, 1, 1, 4, 9, 18, 37, 78, 165, 348]),
  (⟨4, 0, 6, 4, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨4, 0, 7, 4, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨4, 4, 6, 0, false, 0⟩, [0, 0, 0, 2, 6, 14, 32, 72, 158, 340, 724]),
  (⟨4, 4, 7, 0, false, 0⟩, [0, 0, 0, 2, 6, 14, 32, 72, 158, 340, 724]),
  (⟨4, 5, 6, 0, false, 0⟩, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨4, 5, 7, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨4, 6, 6, 0, false, 0⟩, [0, 0, 1, 3, 5, 10, 23, 50, 105, 220, 463]),
  (⟨4, 6, 7, 0, false, 0⟩, [0, 0, 1, 3, 5, 10, 23, 50, 105, 220, 463]),
  (⟨4, 7, 6, 0, false, 0⟩, [0, 0, 1, 1, 3, 8, 17, 36, 77, 164, 347]),
  (⟨4, 7, 7, 0, false, 0⟩, [0, 1, 1, 1, 3, 8, 17, 36, 77, 164, 347]),
  (⟨5, 0, 7, 4, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨5, 4, 7, 0, false, 0⟩, [0, 0, 1, 3, 8, 17, 36, 77, 164, 347, 732]),
  (⟨5, 5, 7, 0, false, 1⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨5, 5, 7, 1, false, 1⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨5, 5, 7, 4, false, 1⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨5, 6, 7, 0, false, 0⟩, [0, 1, 1, 3, 5, 10, 23, 50, 105, 220, 463]),
  (⟨5, 7, 7, 0, false, 1⟩, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨5, 7, 7, 1, false, 1⟩, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨5, 7, 7, 4, false, 1⟩, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨6, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨6, 0, 7, 2, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨6, 0, 7, 4, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨6, 2, 7, 0, false, 0⟩, [0, 0, 2, 4, 6, 14, 32, 68, 142, 298, 628]),
  (⟨6, 3, 7, 0, false, 0⟩, [0, 1, 1, 1, 4, 9, 18, 37, 78, 165, 348]),
  (⟨6, 4, 7, 0, false, 0⟩, [0, 1, 0, 2, 6, 14, 32, 72, 158, 340, 724]),
  (⟨6, 5, 7, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨7, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨7, 0, 7, 1, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨7, 0, 7, 4, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨7, 1, 7, 0, false, 0⟩, [0, 1, 1, 3, 8, 17, 36, 77, 164, 347, 732]),
  (⟨7, 4, 7, 0, false, 0⟩, [0, 1, 1, 3, 8, 17, 36, 77, 164, 347, 732])]

private def endTable : List (Cut × List ℤ) := [
  (⟨0, 0, 0, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 1, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 2, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 3, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 4, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 6, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨0, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨1, 0, 3, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨1, 0, 3, 1, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨1, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨1, 0, 7, 1, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨1, 1, 3, 0, false, 0⟩, [0, 1, 4, 11, 26, 58, 127, 274, 585, 1241, 2624]),
  (⟨1, 1, 7, 0, false, 0⟩, [0, 1, 4, 11, 26, 58, 127, 274, 585, 1241, 2624]),
  (⟨1, 3, 3, 0, false, 0⟩, [0, 1, 3, 7, 16, 37, 82, 176, 373, 788, 1663]),
  (⟨1, 3, 3, 1, false, 0⟩, [0, 1, 3, 7, 16, 37, 82, 176, 373, 788, 1663]),
  (⟨1, 3, 7, 0, false, 0⟩, [0, 1, 3, 7, 16, 37, 82, 176, 373, 788, 1663]),
  (⟨1, 5, 3, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨1, 5, 7, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨1, 7, 3, 0, false, 0⟩, [0, 1, 2, 5, 12, 27, 59, 128, 275, 586, 1242]),
  (⟨1, 7, 3, 1, false, 0⟩, [0, 1, 2, 5, 12, 27, 59, 128, 275, 586, 1242]),
  (⟨1, 7, 7, 0, false, 0⟩, [0, 1, 2, 5, 12, 27, 59, 128, 275, 586, 1242]),
  (⟨2, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨2, 2, 7, 0, false, 0⟩, [0, 1, 4, 9, 22, 51, 112, 239, 506, 1069, 2256]),
  (⟨2, 3, 7, 0, false, 0⟩, [0, 1, 2, 6, 14, 30, 63, 133, 281, 593, 1250]),
  (⟨2, 6, 7, 0, false, 0⟩, [0, 1, 2, 6, 14, 30, 63, 133, 281, 593, 1250]),
  (⟨2, 7, 7, 0, false, 0⟩, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨2, 7, 7, 2, false, 0⟩, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨3, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨3, 0, 7, 1, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨3, 1, 7, 0, false, 0⟩, [0, 1, 4, 11, 26, 58, 127, 274, 585, 1241, 2624]),
  (⟨3, 2, 7, 0, false, 0⟩, [0, 1, 4, 9, 22, 51, 112, 239, 506, 1069, 2256]),
  (⟨3, 2, 7, 1, false, 0⟩, [0, 1, 4, 9, 22, 51, 112, 239, 506, 1069, 2256]),
  (⟨3, 5, 7, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨3, 5, 7, 2, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨3, 6, 7, 0, false, 0⟩, [0, 1, 2, 6, 14, 30, 63, 133, 281, 593, 1250]),
  (⟨3, 6, 7, 1, false, 0⟩, [0, 1, 2, 6, 14, 30, 63, 133, 281, 593, 1250]),
  (⟨4, 0, 6, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨4, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨4, 4, 6, 0, false, 0⟩, [0, 1, 4, 11, 26, 58, 127, 274, 585, 1241, 2624]),
  (⟨4, 4, 7, 0, false, 0⟩, [0, 1, 4, 11, 26, 58, 127, 274, 585, 1241, 2624]),
  (⟨4, 5, 6, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨4, 5, 7, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨4, 6, 6, 0, false, 0⟩, [0, 1, 3, 7, 16, 37, 82, 176, 373, 788, 1663]),
  (⟨4, 6, 7, 0, false, 0⟩, [0, 1, 3, 7, 16, 37, 82, 176, 373, 788, 1663]),
  (⟨4, 7, 6, 0, false, 0⟩, [0, 1, 2, 5, 12, 27, 59, 128, 275, 586, 1242]),
  (⟨4, 7, 7, 0, false, 0⟩, [0, 1, 2, 5, 12, 27, 59, 128, 275, 586, 1242]),
  (⟨5, 0, 7, 1, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨5, 4, 7, 1, false, 0⟩, [0, 0, 1, 3, 7, 15, 31, 64, 134, 282, 594]),
  (⟨5, 5, 7, 0, false, 1⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨5, 5, 7, 1, false, 1⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨5, 6, 7, 1, false, 0⟩, [0, 1, 3, 7, 16, 37, 82, 176, 373, 788, 1663]),
  (⟨5, 7, 7, 0, false, 1⟩, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨5, 7, 7, 1, false, 1⟩, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨6, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨6, 2, 7, 0, false, 0⟩, [0, 1, 4, 9, 22, 51, 112, 239, 506, 1069, 2256]),
  (⟨6, 3, 7, 0, false, 0⟩, [0, 1, 2, 6, 14, 30, 63, 133, 281, 593, 1250]),
  (⟨6, 4, 7, 0, false, 0⟩, [0, 1, 4, 11, 26, 58, 127, 274, 585, 1241, 2624]),
  (⟨6, 5, 7, 0, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨6, 5, 7, 2, false, 0⟩, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (⟨7, 0, 7, 0, true, 1⟩, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (⟨7, 0, 7, 1, true, 1⟩, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (⟨7, 1, 7, 0, false, 0⟩, [0, 1, 4, 11, 26, 58, 127, 274, 585, 1241, 2624]),
  (⟨7, 4, 7, 0, false, 0⟩, [0, 1, 4, 11, 26, 58, 127, 274, 585, 1241, 2624]),
  (⟨7, 4, 7, 1, false, 0⟩, [0, 0, 1, 3, 7, 15, 31, 64, 134, 282, 594])]

private def interior : List Cut := [
  ⟨0, 0, 0, 0, false, 0⟩,
  ⟨0, 0, 0, 0, true, 0⟩,
  ⟨0, 0, 3, 0, true, 0⟩,
  ⟨0, 0, 6, 0, true, 0⟩,
  ⟨0, 0, 7, 0, true, 0⟩,
  ⟨0, 1, 0, 0, false, 0⟩,
  ⟨0, 2, 0, 0, false, 0⟩,
  ⟨0, 3, 0, 0, false, 0⟩,
  ⟨0, 4, 0, 0, false, 0⟩,
  ⟨0, 5, 0, 0, false, 0⟩,
  ⟨0, 6, 0, 0, false, 0⟩,
  ⟨0, 7, 0, 0, false, 0⟩,
  ⟨1, 1, 3, 0, false, 1⟩,
  ⟨1, 1, 7, 0, false, 1⟩,
  ⟨1, 3, 3, 0, false, 1⟩,
  ⟨1, 3, 7, 0, false, 1⟩,
  ⟨1, 5, 3, 0, false, 1⟩,
  ⟨1, 5, 7, 0, false, 1⟩,
  ⟨1, 7, 3, 0, false, 1⟩,
  ⟨1, 7, 7, 0, false, 1⟩,
  ⟨2, 2, 7, 0, false, 1⟩,
  ⟨2, 3, 7, 0, false, 1⟩,
  ⟨2, 6, 7, 0, false, 1⟩,
  ⟨2, 7, 7, 0, false, 1⟩,
  ⟨3, 0, 7, 0, true, 0⟩,
  ⟨3, 1, 7, 0, false, 1⟩,
  ⟨3, 2, 7, 0, false, 1⟩,
  ⟨3, 3, 7, 0, false, 0⟩,
  ⟨3, 5, 7, 0, false, 1⟩,
  ⟨3, 6, 7, 0, false, 1⟩,
  ⟨3, 7, 7, 0, false, 0⟩,
  ⟨4, 4, 6, 0, false, 1⟩,
  ⟨4, 4, 7, 0, false, 1⟩,
  ⟨4, 5, 6, 0, false, 1⟩,
  ⟨4, 5, 7, 0, false, 1⟩,
  ⟨4, 6, 6, 0, false, 1⟩,
  ⟨4, 6, 7, 0, false, 1⟩,
  ⟨4, 7, 6, 0, false, 1⟩,
  ⟨4, 7, 7, 0, false, 1⟩,
  ⟨5, 1, 7, 0, false, 1⟩,
  ⟨5, 3, 7, 0, false, 1⟩,
  ⟨5, 4, 7, 0, false, 1⟩,
  ⟨5, 5, 7, 0, false, 0⟩,
  ⟨5, 6, 7, 0, false, 1⟩,
  ⟨5, 7, 7, 0, false, 0⟩,
  ⟨6, 0, 7, 0, true, 0⟩,
  ⟨6, 2, 7, 0, false, 1⟩,
  ⟨6, 3, 7, 0, false, 1⟩,
  ⟨6, 4, 7, 0, false, 1⟩,
  ⟨6, 5, 7, 0, false, 1⟩,
  ⟨6, 6, 7, 0, false, 0⟩,
  ⟨6, 7, 7, 0, false, 0⟩,
  ⟨7, 0, 7, 0, true, 0⟩,
  ⟨7, 1, 7, 0, false, 1⟩,
  ⟨7, 4, 7, 0, false, 1⟩,
  ⟨7, 5, 7, 0, false, 0⟩]


private def table (e : Bool) := if e then endTable else startTable
private def states (e : Bool) := (table e).map Prod.fst

private def entry (e : Bool) (n : ℕ) (s : Cut) : ℤ :=
  ((List.lookup s (table e)).getD [])[n]?.getD 0

/-- Backward differences for the order-four recurrence. -/
def delta (f : ℕ → ℤ) (n : ℕ) := f (n + 4) - 2 * f (n + 3) - f n

def bend (f : ℕ → ℤ) (n : ℕ) := delta f (n + 2) - 2 * delta f (n + 1) + delta f n

private def cell (e : Bool) (s : Cut) (n : ℕ) := entry e n s

set_option maxHeartbeats 8000000 in
/-- Check the post-mark tables for closure, initialization, ten exact updates
and a vanishing second difference of the recurrence residual. -/
private lemma finite_check (e : Bool) :
    ∀ s ∈ states e, (∀ q ∈ step e 0 s, q ∈ states e) ∧
    entry e 0 s = terminal s ∧
    (∀ i ∈ List.range 10, entry e (i + 1) s = total (step e 0 s) (entry e i)) ∧
    bend (cell e s) 4 = 0 := by
  cases e <;> decide +kernel

private lemma total_eq {v : List Cut} {f g : Cut → ℤ} (h : ∀ s ∈ v, f s = g s) :
    total v f = total v g := by
  unfold total
  rw [List.map_congr_left h]

private lemma exact_entry {e : Bool} {s : Cut} (hs : s ∈ states e)
    (n : ℕ) (hn : n ≤ 10) : suffix e n s = entry e n s := by
  induction n generalizing s with
  | zero => exact (finite_check e s hs).2.1.symm
  | succ n ih =>
    rw [suffix, (finite_check e s hs).2.2.1 n (List.mem_range.mpr hn)]
    exact total_eq (fun q hq => ih ((finite_check e s hs).1 q hq) (by omega))

/-- A homogeneous relation on the suffix counts survives every linear combination. -/
private lemma lift_bend {v : List Cut} {e : Bool} {n : ℕ}
    (h : ∀ q ∈ v, bend (fun j => suffix e j q) n = 0) :
    bend (fun j => total v (suffix e j)) n = 0 := by
  induction v with
  | nil => simp [bend, delta, total]
  | cons s v ih =>
    have h₁ := h s List.mem_cons_self
    have h₂ := ih (fun q hq => h q (List.mem_cons_of_mem s hq))
    simp only [bend, delta, total, List.map_cons, List.sum_cons] at *
    linarith

private lemma universal (e : Bool) (n : ℕ) (hn : 4 ≤ n) :
    ∀ s ∈ states e, bend (fun j => suffix e j s) n = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro s hs
    have h := (finite_check e s hs).2.2.2
    unfold bend delta at *
    simp (disch := decide) only [exact_entry hs]
    exact h
  | succ n hn ih =>
    intro s hs
    exact lift_bend (v := step e 0 s)
      (fun q hq => ih q ((finite_check e s hs).1 q hq))

private lemma interior_check :
    (∀ s ∈ before true 1, s ∈ interior) ∧
    (∀ s ∈ interior, (∀ q ∈ step true 0 s, q ∈ interior) ∧
      ∀ q ∈ step true 2 s, step true 0 q = []) := by
  decide +kernel

/-- A214121. No path stops in the middle of an interior column. -/
theorem middle (i r : ℕ) : count true (i + 1) 2 (r + 1) = 0 := by
  have h : ∀ s ∈ before true (i + 1), s ∈ interior := by
    induction i with
    | zero => exact interior_check.1
    | succ i ih =>
      rw [before]
      intro q hq
      obtain ⟨s, hs, hq⟩ := List.mem_flatMap.mp hq
      exact (interior_check.2 s (ih s hs)).1 q hq
  have z : ∀ q ∈ roots true (i + 1) 2, suffix true (r + 1) q = 0 := by
    intro q hq
    obtain ⟨s, hs, hq⟩ := List.mem_flatMap.mp hq
    rw [suffix, (interior_check.2 s (h s hs)).2 q hq]
    rfl
  unfold count
  rw [total_eq (g := fun _ => 0) z]
  simp [total]


structure Rule where
  byEnd : Bool
  pos : ℕ
  mark : ℕ
  first : ℕ
  intercept : ℤ
  slope : ℤ
  deriving DecidableEq

/-- The recurrence at rectangle length j + pos + 5 has right side
intercept + slope * j, beginning at j = first. -/
def laws : List Rule := [
  ⟨false, 0, 1, 1, 2, 0⟩,
  ⟨false, 0, 2, 1, 0, 0⟩,
  ⟨false, 1, 1, 4, 0, 0⟩,
  ⟨false, 1, 2, 1, -8, 0⟩,
  ⟨true, 0, 1, 3, 8, 0⟩,
  ⟨true, 1, 1, 3, 2, -2⟩,
  ⟨true, 2, 1, 3, 0, -8⟩,
  ⟨true, 3, 1, 3, -8, -20⟩,
  ⟨true, 4, 1, 4, -30, -46⟩,
  ⟨true, 5, 1, 5, -84, -104⟩,
  ⟨true, 6, 1, 4, -202, -226⟩]

def Rule.rhs (l : Rule) (j : ℕ) := l.intercept + l.slope * j
def Rule.seq (l : Rule) := count l.byEnd l.pos l.mark

private def sample (e : Bool) (i m r : ℕ) := total (roots e i m) (entry e r)

private lemma exact_sample {e : Bool} {i m : ℕ}
    (h : ∀ s ∈ roots e i m, s ∈ states e) (r : ℕ) (hr : r ≤ 10) :
    count e i m r = sample e i m r :=
  total_eq (fun s hs => exact_entry (h s hs) r hr)

set_option maxHeartbeats 16000000 in
private lemma base_cases :
    ∀ l ∈ laws, l.first ≤ 5 ∧
      (∀ s ∈ roots l.byEnd l.pos l.mark, s ∈ states l.byEnd) ∧
      ∀ j ∈ List.range 7, l.first ≤ j →
        delta (sample l.byEnd l.pos l.mark) j = l.rhs j := by
  decide +kernel

/-- All four corrected start laws and seven side-end laws. -/
theorem recurrence (l : Rule) (hl : l ∈ laws) (j : ℕ) (hj : l.first ≤ j) :
    delta l.seq j = l.rhs j := by
  obtain ⟨h₀, h, init⟩ := base_cases l hl
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < 7
    · specialize init j (List.mem_range.mpr small) hj
      unfold Rule.seq delta
      simp (disch := omega) only [exact_sample h]
      exact init
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have eq : bend l.seq k = 0 :=
      lift_bend (v := roots l.byEnd l.pos l.mark)
        (fun q hq => universal l.byEnd k (by omega) q (h q hq))
    rw [bend, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)] at eq
    simp only [Rule.rhs, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at eq ⊢
    linarith

private lemma boundary_check :
    (∀ s ∈ roots true 0 2, s ∈ states true) ∧
    (∀ j ∈ List.range 11, 1 ≤ j → sample true 0 2 j = 2 * (j - 1 : ℤ)) := by
  decide +kernel

/-- The middle cell of the first column attracts 2(n-2) paths for n ≥ 2. -/
theorem boundary (r : ℕ) (hr : 1 ≤ r) : count true 0 2 r = 2 * (r - 1 : ℤ) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases small : r < 11
    · rw [exact_sample boundary_check.1 r (by omega)]
      exact boundary_check.2 r (List.mem_range.mpr small) hr
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 6 := ⟨r - 6, by omega⟩
    have eq : bend (count true 0 2) k = 0 :=
      lift_bend (v := roots true 0 2)
        (fun q hq => universal true k (by omega) q (boundary_check.1 q hq))
    unfold bend delta at eq
    simp (disch := omega) only [ih] at eq
    push_cast at eq ⊢
    linarith

/-- The literal printed first-column lag fails in columns two, three and four
at n = 6, 10 and 8 respectively. The fourth expression includes the +8. -/
theorem printed_errors :
    count false 0 2 5 - 2 * count false 0 2 4 - count false 0 1 1 = 1 ∧
    count false 1 1 8 - 2 * count false 1 1 7 - count false 0 1 5 = -26 ∧
    count false 1 2 6 - 2 * count false 1 2 5 - count false 0 1 3 + 8 = -7 := by
  have h (i m : ℕ) (hi : i ≤ 1) (hm : m = 1 ∨ m = 2) :
      ∀ s ∈ roots false i m, s ∈ states false := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rcases hm with rfl | rfl <;> decide +kernel
  have eq (i m n : ℕ) (hi : i ≤ 1) (hm : m = 1 ∨ m = 2) (hn : n ≤ 10) :
      count false i m n = sample false i m n := exact_sample (h i m hi hm) n hn
  simp (disch := omega) only [eq]
  decide +kernel

end Gribble
