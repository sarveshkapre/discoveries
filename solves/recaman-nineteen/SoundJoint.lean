import Ordering

namespace WitnessDescent.Reverse.Joint
open Finset
open scoped Classical
noncomputable section

variable {u : ℕ → ℤ} {s a i j t N : ℕ} {q b z v g d : ℤ} {x y : Query}

variable {cs : List Cell}

lemma home : AtPoint u s s zero := by simp [AtPoint,zero]
lemma start : Aligned u s s 0 := by simp [Aligned,D]

end
end WitnessDescent.Reverse.Joint
