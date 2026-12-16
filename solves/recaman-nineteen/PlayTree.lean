import Joint

namespace WitnessDescent.Reverse.Joint

def step (e : Int) (x : Query) : Query := ⟨x.z+e, x.r+(x.z+e)⟩

end WitnessDescent.Reverse.Joint
