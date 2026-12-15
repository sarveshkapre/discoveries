import Clock

namespace WitnessDescent.Reverse.Joint

deriving instance DecidableEq for Query

def viable (q g : Int) (x : Query) (d : Int) (ys : List Query) :=
  ys.filter fun y => (arrive q g x d y).isSome

/-- Can at least k requests be visited, in some order? A positive answer
keeps the branch open. Impossible requests disappear for this call only. -/
def meet (q g : Int) (x : Query) (d : Int) (ys : List Query) : Nat → Bool
  | 0 => true
  | k+1 =>
    let ws := viable q g x d ys
    if ws.length < k+1 then false
    else if k == 0 then true
    else ws.any fun y =>
      match arrive q g x d y with
      | none => false
      | some e => meet q g y e (ws.erase y) k

end WitnessDescent.Reverse.Joint
