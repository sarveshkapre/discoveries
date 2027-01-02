import Sharing.Path.PairBridge

/-! # Degree cap and a single policy for all families -/
namespace PairBridge
open Arrival Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {n d a : ℕ} [NeZero n] {E : Graph} {S : Team}

theorem block_frame (m : ℕ) : Network.Frame (block m) (m+4) 2 (m+4) := by
  constructor
  · intro i j
    unfold block chain edge
    omega
  · intro i
    unfold block chain edge
    omega
  · intro i _
    let x := if i = m then m+2 else if i = m+1 then m+3 else if i = m+2 then m else m+1
    let y := if i = m then m+1 else m
    have sub : Network.before (block m) i (m+4) ⊆ {x,y} := by
      intro j hj
      rw [Network.mem_before] at hj
      simp only [mem_insert,mem_singleton]
      unfold block chain edge at hj
      unfold x y
      split_ifs <;> omega
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  · intro S sub _
    exact (card_le_card sub).trans (by simp)

theorem obstruction (m : ℕ) (δ : ℝ) (h : Hyper.universal (m+4) 2 (2-δ)) :
    δ ≤ 1/(2*(m:ℝ)+2) := by
  obtain ⟨D,ok⟩ := to_graph (block_frame m) h
  have self : Fits (block m) (m+4) (block m) (m+4) :=
    ⟨id,fun _ hi ↦ hi,fun _ _ _ _ eq ↦ eq,fun _ _ _ _ ↦ Iff.rfl⟩
  have lower := price ok self
  unfold barrier at lower
  linarith

def uniform (n : ℕ) [NeZero n] (δ : ℝ) :=
  ∀ d : ℕ, 2 ≤ d → Hyper.universal n d (d-δ)

end
end PairBridge
