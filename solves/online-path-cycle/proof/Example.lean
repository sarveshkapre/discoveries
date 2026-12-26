import OneDealer
import Pair

/-!
# The running example in actual table coordinates

Positions and slots start at zero. For seating B A F C D E G, the first six arrival
times are 1, 0, 5, 2, 3, 4. The last one is implicit. `issue` checks six displayed
entries. The final theorem pins the pair of observations to the bijection in `Pair`.
-/

namespace Unified.Opening
open Seven Matrix

-- The printed order 2, 1, 6, 3, 4, 5, 7 is zero-based in the formal model.
def seating : List ℕ := [1, 0, 5, 2, 3, 4]
def a (v : V) (k : K) := (code data).A (addr seating v) k
def b (v : V) (k : K) := (code data).B (addr seating v) k
def ev (i : I) : F := 5 ^ i.val
def basis (i j : J) : F := if i = j then 1 else 0
-- Pads labeled 5 and 15 have indices 1 and 11 in the pad block.
-- Evaluate only six entries of the large dealer table.
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem coeffs :
    (∀ i, a 1 1 i = 0 ∧ a 0 1 i = ev i ∧ a 0 4 i = 0 ∧
      a 3 1 i = 0 ∧ a 2 2 i = ev i ∧ a 6 1 i = 0) ∧
    (∀ j, b 1 1 j = basis 1 j ∧ b 0 1 j = basis 1 j ∧ b 0 4 j = basis 11 j ∧
      b 3 1 j = basis 11 j ∧ b 2 2 j = basis 1 j ∧ b 6 1 j = basis 11 j + basis 1 j) := by decide +kernel

noncomputable def slot (s : Sec) (r : Pad) (v : V) (k : K) :=
  enc (code data) (addr seating v) s r k

/-- The actual six selected entries, for arbitrary secret coefficients and pads. -/
theorem issue (s : Sec) (r : Pad) :
    slot s r 1 1 = r 1 ∧ slot s r 0 1 = r 1 + ev ⬝ᵥ s ∧
    slot s r 0 4 = r 11 ∧ slot s r 3 1 = r 11 ∧
    slot s r 2 2 = r 1 + ev ⬝ᵥ s ∧ slot s r 6 1 = r 11 + r 1 := by
  have lin (v : V) (k : K) : slot s r v k = a v k ⬝ᵥ s + b v k ⬝ᵥ r := rfl
  have unit (i : J) : basis i ⬝ᵥ r = r i := by simp [dotProduct, basis]
  obtain ⟨hSecret, hPad⟩ := coeffs
  -- Split pointwise conjunctions once, then identify the entire coefficient vectors.
  simp only [forall_and] at hSecret hPad
  obtain ⟨ha, hb, hwB, hwC, hf, hg⟩ := hSecret
  obtain ⟨ra, rb, rwB, rwC, rf, rg⟩ := hPad
  have zeroRow : (fun _ : I => (0 : F)) = 0 := rfl
  simp only [lin, funext ha, funext hb, funext hwB, funext hwC, funext hf, funext hg, zeroRow,
    funext ra, funext rb, funext rwB, funext rwC, funext rf,
    show b 6 1 = basis 11 + basis 1 from funext rg,
    zero_dotProduct, add_dotProduct, unit, add_zero, add_comm, true_and]

/-- The two numbers seen by F and G are exactly the output of the bijection on page 2.
The full coalition privacy proof is in `Seven.perfect`. -/
theorem issued_pair (s : Sec) (r : Pad) :
    (slot s r 2 2, slot s r 6 1) = observedPair (ev ⬝ᵥ s) (r 1, r 11) := by
  obtain ⟨_, _, _, _, hF, hG⟩ := issue s r
  exact Prod.ext hF hG

end Unified.Opening
