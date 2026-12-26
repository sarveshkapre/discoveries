module
-- Adapted from the Apache 2.0 sources cited in the README. Module headers and imports were updated.

public import Mathlib.Data.Fintype.Pi
public import MatchWindow

@[expose] public section

namespace MatchProjected

theorem six_orders : ∀ o : Fin 4 → Bool, (List.ofFn o).count true = 2 →
    o = ![false,false,true,true] ∨
    o = ![false,true,false,true] ∨
    o = ![false,true,true,false] ∨
    o = ![true,false,false,true] ∨
    o = ![true,false,true,false] ∨
    o = ![true,true,false,false] := by decide

end MatchProjected
