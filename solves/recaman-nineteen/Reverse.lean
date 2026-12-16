import Init

/-!
Read a word from right to left, starting at a first violation. Every nonempty
suffix must have positive gain. A query carries a height offset and the remaining area needed for its witness.
-/
namespace WitnessDescent.Reverse

structure Query where
  z : Int
  r : Int
  deriving Repr

structure Cell where
  credit : Int
  live : Option Query
  deriving Repr

def shift (c : Int) (cell : Cell) : Cell :=
  match cell.live with
  | none => cell
  | some ⟨z,r⟩ =>
    let a := z+c
    let b := r+a
    if a == 0 && b == 0 then ⟨cell.credit,none⟩
    else ⟨cell.credit,some ⟨a,b⟩⟩

def up (h : Int) (cs : List Cell) : List Cell :=
  ⟨h,some ⟨-1,-1⟩⟩ :: cs.map (shift 1)

def down (h : Int) (cs : List Cell) : List Cell :=
  ⟨h,none⟩ :: cs.map (shift (-1))

end WitnessDescent.Reverse
