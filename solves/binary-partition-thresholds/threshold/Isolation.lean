import Machine
namespace AtlasPartitions.Isolation
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

abbrev Node := Bag 64 × Option Nat
def remStep (b : Nat) (w : Option Nat) : Option Nat :=
  w.bind fun i => if i%2=b then some (i/2) else none
def root (h : Nat) : Node := ([[1]], if h=23 then some 5 else none)
def edge (h b : Nat) (t : Node) : Node :=
  (nextS 32 h b t.1,remStep b t.2)

def clear (P : Poly 64) := (P.headD 0 + P.headD 0 != 0)
def guardRow (h : Nat) (r : Node) : Bool :=
  r.2 == some 0 || r.1.all clear || !(clean (zeros 32 h 6 r.1))

def visit (h : Nat) : Nat → List Node → List Node → List Node
  | 0,_,seen => seen
  | _+1,[],seen => seen
  | n+1,r::todo,seen =>
    let r0 := edge h 0 r
    let r1 := edge h 1 r
    let a := if seen.contains r0 then [] else [r0]
    let b := if seen.contains r1 || r1 == r0 then [] else [r1]
    visit h n (a++b++todo) (a++b++seen)

def rows (h : Nat) := visit h 1600 [root h] [root h]
def check (h : Nat) : Bool :=
  let L := rows h
  L.contains (root h) && L.all fun r =>
    guardRow h r && L.contains (edge h 0 r) && L.contains (edge h 1 r)
def full := (List.range 32).all fun i => check (i+1)
end AtlasPartitions.Isolation
