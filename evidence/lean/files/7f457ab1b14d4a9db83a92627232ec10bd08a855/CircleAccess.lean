import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Fin

namespace CircleAccess

/-- Seat numbers increase clockwise. Bit seven is reserved for the secret. -/
def coalition (m : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => m.testBit i.val)

/-- Some starting seat and its four successors belong to the coalition. -/
def qualified (m : ℕ) : Bool :=
  (List.finRange 7).any fun start =>
    (List.finRange 5).all fun offset => m.testBit ((start.val + offset.val) % 7)

def relabel (m shift : ℕ) (reflect : Bool) : ℕ :=
  (List.range 7).foldl (fun acc i =>
    if m.testBit i then acc + 2 ^ ((shift + (if reflect then 7 - i else i)) % 7) else acc) 0

/-- The numerically least mask reached by a rotation or reflection. -/
def orbit (m : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc k => min acc (min (relabel m k false) (relabel m k true))) (m % 128)

end CircleAccess
