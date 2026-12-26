module

public import CoverBudget

@[expose] public section

namespace A369819

def TailBelow (q v u j Q V U J : ℤ) : Prop :=
  q < Q ∨ q = Q ∧ (v < V ∨ v = V ∧ (u < U ∨ u = U ∧ j < J))

/-- Euclidean digit bounds, with the boundary restrictions of the smaller radices. -/
def CanonicalBlock (h m Q V U J U₀ J₀ q v u j : ℤ) : Prop :=
  (0 ≤ q ∧ q ≤ Q) ∧ (0 ≤ v ∧ v ≤ m) ∧ (0 ≤ u ∧ u ≤ h) ∧ (0 ≤ j ∧ j ≤ h) ∧
  (u = h → j = 0) ∧ (v = m → u < U₀ ∨ u = U₀ ∧ j < J₀) ∧
  (q = Q → v < V ∨ v = V ∧ (u < U ∨ u = U ∧ j < J))

end A369819
