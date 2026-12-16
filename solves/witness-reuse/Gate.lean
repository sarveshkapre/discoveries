import Init

/-!
Read a word from right to left, starting at a first violation. Every nonempty
suffix must have positive gain. The stored credits ignore unwitnessed rises.
A query carries an offset, residual area and the descents already included.
-/
namespace WitnessDescent.Gate

structure Query where
  z : Int
  r : Int
  d : Int
  deriving Repr

structure Cell where
  credit : Int
  live : Option Query
  deriving Repr

def shift (c : Int) (cell : Cell) : Cell :=
  match cell.live with
  | none => cell
  | some ⟨z,r,d⟩ =>
    let a := z+c
    let b := r+a
    if a == 0 && b == 0 then ⟨cell.credit,none⟩
    else ⟨cell.credit,some ⟨a,b,d + if c = -1 then 1 else 0⟩⟩

def free (w : Bool) : Int := if w then 8 else 7

def budget (w : Bool) (g : Int) : Int :=
  if w then
    if 7 ≤ g then 25 else if 6 ≤ g then 23 else if 5 ≤ g then 19 else 17
  else if 6 ≤ g then 21 else if 5 ≤ g then 17 else 15

def possible (w : Bool) (g : Int) (x : Query) : Bool :=
  let z := x.z
  let b := budget w g - x.d
  let y := b-z
  free w ≤ g || (0 ≤ b && 0 ≤ y && z*(z+1)-2*x.r ≤ 2*b*b && 2*x.r+z*(z-1) ≤ 2*y*y)

/-- Both counts are lower bounds on skipped rises. The second applies only if we stop. -/
def scan (w : Bool) : List Cell → Option (Int × Int)
  | [] => some (0,0)
  | c::cs =>
    match scan w cs with
    | none => none
    | some (lo,hi) =>
      let v := match c.live with
        | none => (lo,hi)
        | some x => (if possible w (c.credit-lo) x then lo else lo+1,
                     if free w ≤ c.credit-hi then hi else hi+1)
      if v.1 < c.credit then some v else none

def up (h : Int) (cs : List Cell) : List Cell :=
  ⟨h,some ⟨-1,-1,0⟩⟩ :: cs.map (shift 1)

def down (h : Int) (cs : List Cell) : List Cell :=
  ⟨h,none⟩ :: cs.map (shift (-1))

/-- True means every continuation has been ruled out, including stopping now.
Reaching the depth limit on an open branch returns false. -/
def closed (w : Bool) : Nat → Int → List Cell → Bool
  | 0, _, _ => false
  | fuel+1, g, cs =>
    match scan w cs with
    | none => true
    | some (_,all) =>
      let a := g + 1
      let b := g - 1
      decide (g ≤ all) && closed w fuel a (up a cs) && closed w fuel b (down b cs)
end WitnessDescent.Gate

namespace WitnessDescent.Gate
/-! Splitting the first few levels changes only the order of evaluation. -/
def jobs (w : Bool) (fuel : Nat) : Nat → Int → List Cell → List (Task Bool)
  | 0, g, cs => [Task.spawn fun _ => closed w fuel g cs]
  | depth+1, g, cs =>
    match scan w cs with
    | none => []
    | some (_,all) =>
      let a := g+1
      let b := g-1
      if g ≤ all then
        jobs w fuel depth a (up a cs) ++ jobs w fuel depth b (down b cs)
      else [Task.pure false]

def run (w : Bool) (fuel depth : Nat) : Bool :=
  (jobs w fuel depth 0 []).all Task.get

theorem jobs_eq (w : Bool) (g : Int) (fuel depth : Nat) (cs : List Cell) :
    (jobs w fuel depth g cs).all Task.get = closed w (fuel+depth) g cs := by
  induction depth generalizing g cs with
  | zero =>
    simp [jobs, Task.spawn]
  | succ d ih =>
    rw [show fuel + d.succ = fuel+d+1 from rfl, jobs, closed]
    cases scan w cs with
    | none => rfl
    | some v =>
      dsimp only
      split
      · rename_i ht
        rw [List.all_append, ih, ih, decide_eq_true ht, Bool.true_and]
      · rename_i hf
        rw [decide_eq_false hf]
        rfl

theorem run_eq (w : Bool) (fuel depth : Nat) :
    run w fuel depth = closed w (fuel+depth) 0 [] :=
  jobs_eq w 0 fuel depth []
end WitnessDescent.Gate
