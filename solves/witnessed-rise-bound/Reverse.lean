import Init

/-!
Read a word from right to left, starting at a first violation. Every nonempty
suffix must have positive gain. The stored credits ignore unwitnessed rises.
A query carries a height offset and the remaining area needed for its witness.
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

def possible (q g lost : Int) (x : Query) : Bool :=
  let z := x.z
  let b := g - q*(z+lost) - 1
  let y := b-z
  0 ≤ b && 0 ≤ y && z*(z+1)-2*x.r ≤ 2*b*b && 2*x.r+z*(z-1) ≤ 2*y*y

/-- The first count is a lower bound on losses. The second is exact if we stop now. -/
def scan (q g : Int) : List Cell → Option (Int × Int)
  | [] => some (0,0)
  | c::cs =>
    match scan q g cs with
    | none => none
    | some (lo,all) =>
      let v := match c.live with
        | none => (lo,all)
        | some x => (if possible q g lo x then lo else lo+1, all+1)
      if q*v.1 < c.credit then some v else none

def up (h : Int) (cs : List Cell) : List Cell :=
  ⟨h,some ⟨-1,-1⟩⟩ :: cs.map (shift 1)

def down (h : Int) (cs : List Cell) : List Cell :=
  ⟨h,none⟩ :: cs.map (shift (-1))

/-- True means every continuation has been ruled out, including stopping now.
Reaching the depth limit on an open branch returns false. -/
def closed (q : Int) : Nat → Int → List Cell → Bool
  | 0, _, _ => false
  | fuel+1, g, cs =>
    match scan q g cs with
    | none => true
    | some (_,all) =>
      let a := g + q
      let b := g - q - 1
      decide (g ≤ q*all) && closed q fuel a (up a cs) && closed q fuel b (down b cs)
end WitnessDescent.Reverse

namespace WitnessDescent.Reverse
/-! Splitting the first few levels changes only the order of evaluation. -/
def jobs (q : Int) (fuel : Nat) : Nat → Int → List Cell → List (Task Bool)
  | 0, g, cs => [Task.spawn fun _ => closed q fuel g cs]
  | depth+1, g, cs =>
    match scan q g cs with
    | none => []
    | some (_,all) =>
      let a := g+q
      let b := g-q-1
      if g ≤ q*all then
        jobs q fuel depth a (up a cs) ++ jobs q fuel depth b (down b cs)
      else [Task.pure false]

def run (q : Int) (fuel depth : Nat) : Bool :=
  (jobs q fuel depth 0 []).all Task.get

theorem jobs_eq (q g : Int) (fuel depth : Nat) (cs : List Cell) :
    (jobs q fuel depth g cs).all Task.get = closed q (fuel+depth) g cs := by
  induction depth generalizing g cs with
  | zero =>
    simp [jobs, Task.spawn]
  | succ d ih =>
    rw [show fuel + d.succ = fuel+d+1 from rfl, jobs, closed]
    cases scan q g cs with
    | none => rfl
    | some v =>
      dsimp only
      split
      · rename_i ht
        rw [List.all_append, ih, ih, decide_eq_true ht, Bool.true_and]
      · rename_i hf
        rw [decide_eq_false hf]
        rfl

theorem run_eq (q : Int) (fuel depth : Nat) :
    run q fuel depth = closed q (fuel+depth) 0 [] :=
  jobs_eq q 0 fuel depth []
end WitnessDescent.Reverse
