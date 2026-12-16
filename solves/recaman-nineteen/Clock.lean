import Reverse

/-! A descent clock between two possible witness origins, read backwards.
The value of a query is twice its signed down-step sum. -/
namespace WitnessDescent.Reverse.Joint

def zero : Query := ⟨0,0⟩

def value (x : Query) := 2*x.r - x.z*(x.z+1)

def capTerm (q b z j : Int) := min (2*(j-z)-1) (max (-2*z) (2*((b-j)/q)-1))

def total (q b z : Int) : Nat → Int
  | 0 => 0
  | n+1 => total q b z n + capTerm q b z (n+1)

/-- Look for a plausible increment to the descent clock. -/
def seek (q b z v : Int) (k : Nat) (f : Int) : Nat → Option Int
  | 0 => none
  | fuel+1 =>
    let t := (k : Int)
    if z ≤ t && -2*t*t ≤ v && (v-2*t)%4 == 0 && v ≤ 2*f then some t
    else seek q b z v (k+1) (f + capTerm q b z (t+1)) fuel

def arrive (q g : Int) (x : Query) (d : Int) (y : Query) : Option Int :=
  let z := y.z-x.z
  let b := g-q*y.z-d
  let v := value y - value x + 4*z*d
  (seek q b z v 0 0 (b+1).toNat).map (d+·)

end WitnessDescent.Reverse.Joint
