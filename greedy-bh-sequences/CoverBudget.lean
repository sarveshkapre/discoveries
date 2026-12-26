module

public import UpperBudget

@[expose] public section

namespace A369819

/-- A choice of carries is a certificate for a one-copy signed collision. -/
def CarryBudget (h a m e Q V U J p q v u j d0 d1 d2 d3 : ℤ) : Prop :=
  let b := q-d0*Q+d1
  let c := v-d0*V-d1*m+d2
  let d := u-d0*U-d1*m-d2*h+d3
  let t := j-d0*J-d1*e-d2-d3*a
  0 ≤ p+d0 ∧ p+d0+mass b c d t ≤ h ∧ mass (-b) (-c) (-d) (-t) < h

def HasCarry (h a m e Q V U J p q v u j : ℤ) : Prop :=
  ∃ d0 d1 d2 d3 : ℤ, CarryBudget h a m e Q V U J p q v u j d0 d1 d2 d3

end A369819
