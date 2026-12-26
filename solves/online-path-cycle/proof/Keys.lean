import PathLower
import WholeCycle
import Reports

/-! Delete the last arrival without changing any earlier assignment.
    The six-vertex definition is the one in the separate path proof.
    Its bit rows have width six. The cycle uses width seven. -/
namespace Unified
open CsirmazAudit Finset

def keep := (Fin.castSucc : Six.V → Seven.V)

/-- Insert one zero bit per row of the visible adjacency matrix, keeping the arrival time. -/
def widen (a : Six.Addr) : Seven.Addr :=
  (a.1, ((List.range 6).map fun j => ((a.2 >>> (6 * j)) % 64) <<< (7 * j)).sum)

def agrees (p : List ℕ) :=
  (List.finRange 6).all fun i => decide (widen (Six.addr p i) = Seven.addr p (keep i))

-- Compare both encodings at each of six times in all 720 orders.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 14000 in
theorem all_agree :
    ([0, 1, 2, 3, 4, 5] : List ℕ).permutations'.all agrees = true := by decide +kernel

/-- Either order of restriction and history encoding gives the same table address. -/
theorem earlier {p : List ℕ} (hp : Six.valid p) :
    widen ∘ Six.addr p = Seven.addr p ∘ keep := by
  have hOrder := List.all_eq_true.mp all_agree p (List.mem_permutations'.mpr hp)
  unfold agrees at hOrder
  funext i
  exact of_decide_eq_true (p := widen (Six.addr p i) = Seven.addr p (keep i))
    (List.all_eq_true.mp hOrder i (List.mem_finRange _))

end Unified
