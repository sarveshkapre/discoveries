import Gate

namespace WitnessDescent.Gate.Tight
def stepMiss (edge : Bool) (c : Cell) (m : Int) : Int :=
  match c.live with
  | none => m
  | some x =>
    if possible true 1 x && (!edge || (x.z < 0 && 0 ≤ x.r && (x.z < -1 || x.r == 0)))
    then m else m+1

/-- Test strict gain at every nonempty suffix. -/
def scan (edge : Bool) : List Cell → Option Int
  | [] => some 0
  | c::cs =>
    match scan edge cs with
    | none => none
    | some m =>
      let v := stepMiss edge c m
      if v < c.credit then some v else none

/-- At the left endpoint only, zero gain is also possible. -/
def ending : List Cell → Bool
  | [] => false
  | c::cs =>
    match scan true cs with
    | none => false
    | some m => decide (stepMiss true c m ≤ c.credit)

def one := [true]
def four := [false,true,true,true]
def ten := [false,false,true,true,true,true,false,true,true,true]
def block (w : List Bool) : Bool := decide (w = one ∨ w = four ∨ w = ten)

def tree : Nat → Int → List Cell → List Bool → Bool
  | 0,_,_,_ => false
  | fuel+1,g,cs,w =>
    (!ending cs || block w) &&
    match scan false cs with
    | none => true
    | some _ => tree fuel (g+1) (up (g+1) cs) (true::w) &&
                tree fuel (g-1) (down (g-1) cs) (false::w)

def jobs (fuel : Nat) : Nat → Int → List Cell → List Bool → List (Task Bool)
  | 0,g,cs,w => [Task.spawn fun _ => tree fuel g cs w]
  | d+1,g,cs,w =>
    if !ending cs || block w then
      match scan false cs with
      | none => []
      | some _ => jobs fuel d (g+1) (up (g+1) cs) (true::w) ++
                  jobs fuel d (g-1) (down (g-1) cs) (false::w)
    else [Task.pure false]

theorem jobs_eq (g : Int) (fuel depth : Nat) (cs : List Cell) (w : List Bool) :
    (jobs fuel depth g cs w).all Task.get = tree (fuel+depth) g cs w := by
  induction depth generalizing g cs w with
  | zero => simp [jobs,Task.spawn]
  | succ d ih =>
    rw [show fuel + d.succ = fuel+d+1 from rfl,jobs,tree]
    split
    · rename_i yes
      rw [yes,Bool.true_and]
      cases scan false cs with
      | none => rfl
      | some _ => simp only [List.all_append,ih]
    · rename_i no
      rw [Bool.eq_false_iff.mpr no]
      rfl

def run (fuel depth : Nat) : Bool := (jobs fuel depth 0 [] []).all Task.get
theorem run_eq (fuel depth : Nat) :
    run fuel depth = tree (fuel+depth) 0 [] [] := jobs_eq 0 fuel depth [] []
end WitnessDescent.Gate.Tight
