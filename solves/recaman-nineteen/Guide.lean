import PlayTree

/-! A guide prescribes where to split the word tree and the
subset of pending queries to try at a leaf. Its contents are untrusted.
A malformed query index simply omits a test. -/
namespace WitnessDescent.Reverse.Joint

def codeAt (tape : ByteArray) (i : Nat) := (tape[i]?.getD 0).toNat

def pick (tape : ByteArray) (p count : Nat) (ys : List Query) : List Query :=
  (List.range count).filterMap fun i => ys[codeAt tape (p+i) - 35]?

def nextPair (left : Option Nat) (right : Nat → Option Nat) : Option Nat :=
  match left with
  | none => none
  | some p => right p

/-- Code 35 expands both steps. Code 36 tests the record or a forbidden
witness. A larger code selects a list of required queries by index. -/
def inspectTree (q cap : Int) (tape : ByteArray) :
    Nat → Nat → Int → List Cell → List Query → Option Nat
  | 0, _, _, _, _ => none
  | fuel+1, p, g, cs, ds =>
    if cap < g then none else
    let c := codeAt tape p
    if c == 35 then
      let a := g+q
      let b := g-q-1
      nextPair (inspectTree q cap tape fuel (p+1) a (up a cs) (ds.map (step 1)))
        fun r => inspectTree q cap tape fuel r b (down b cs) (⟨-1,-1⟩ :: ds.map (step (-1)))
    else if c == 36 then
      if (!cs.isEmpty && g ≤ 0) || ds.any (fun x => x.z == 0 && x.r == 0)
      then some (p+1) else none
    else
      let ws := pick tape (p+1) (c-36) (cs.filterMap Cell.live).reverse
      if meet q (g-1) zero 0 ws ws.length then none else some (p+1+(c-36))

def verified (q cap : Int) (fuel : Nat) (tape : ByteArray) : Bool :=
  inspectTree q cap tape fuel 0 0 [] [] == some tape.size

end WitnessDescent.Reverse.Joint
