import Sharing.Graph.Optimum

/-! # The graph construction sends linear packets of the claimed size
-/
namespace Frontier
open Arrival Network Polynomial Finset Module
noncomputable section
open scoped Classical

variable {E : Graph} {h i q : ℕ} [Fact q.Prime]

/-- The finite policy is the evaluation of this linear encoder. -/
def linearSend (q h : ℕ) [Fact q.Prime] (a : ℕ × Graph) :
    (Key q h × Pads q) →ₗ[ZMod q] Message q h a where
  toFun x := send a x.1 x.2
  map_add' x y := by
    funext t
    simp [send,value,poly,eval_add,mul_add]
    ring
  map_smul' c x := by
    funext t
    simp [send,value,poly,eval_smul]
    ring

theorem graph_symbols (g : Frame E (h+3) 2 (h+3)) (hh : 2 ≤ h) (big : 3 ≤ q)
    (bound : (h+3) * width h ≤ q) :
    correct (run (policy q h) E) E (h+3) ∧
    finrank (ZMod q) (Key q h) = 2*h ∧
    ∀ i, i < h+3 →
      finrank (ZMod q) (Message q h (report E i)) ≤ 4*h-1 ∧
      ∀ s r, send (report E i) s r = linearSend q h (report E i) (s,r) := by
  refine ⟨perfect g hh big bound, by simp [Key],fun i hi ↦ ⟨?_,fun _ _ ↦ rfl⟩⟩
  have b := (strategy g hh (le_refl _)).1.budget i hi
  simpa only [Message,finrank_pi,Fintype.card_coe,issued hi,width] using b

end
end Frontier
