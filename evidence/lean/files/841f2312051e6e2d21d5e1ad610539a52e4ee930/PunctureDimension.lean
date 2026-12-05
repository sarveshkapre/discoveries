import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace PunctureDimension

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem intersectionBound (U W : Submodule F V) :
    Module.finrank F U + Module.finrank F W ≤
      Module.finrank F V + Module.finrank F (U ⊓ W : Submodule F V) := by
  have sum := Submodule.finrank_sup_add_finrank_inf_eq U W
  have le := Submodule.finrank_le (U ⊔ W)
  omega

theorem meetInPuncturedBCH (candidate rm : Submodule F V)
    (ambient : Module.finrank F V = 24) (hCandidate : 20 ≤ Module.finrank F candidate)
    (hRM : Module.finrank F rm = 22) :
    18 ≤ Module.finrank F (candidate ⊓ rm : Submodule F V) := by
  have bound := intersectionBound candidate rm
  omega

theorem meetFiveSpace (candidate bad : Submodule F V)
    (ambient : Module.finrank F V = 22) (hCandidate : 18 ≤ Module.finrank F candidate)
    (hBad : Module.finrank F bad = 5) :
    1 ≤ Module.finrank F (candidate ⊓ bad : Submodule F V) := by
  have bound := intersectionBound candidate bad
  omega

theorem meetAffineFunctions (candidate functions : Submodule F V)
    (ambient : Module.finrank F V = 22) (hCandidate : 18 ≤ Module.finrank F candidate)
    (hFunctions : Module.finrank F functions = 6) :
    2 ≤ Module.finrank F (candidate ⊓ functions : Submodule F V) := by
  have bound := intersectionBound candidate functions
  omega

end PunctureDimension
