import Sharing.Graph.GraphDealer
import Sharing.Results.Saving

/-! # Exact worst case on degree-two graphs

One dealer works at the stated price simultaneously for every simple graph
of maximum degree two. Even a dealer designed for the single hardest graph
(the four-path with isolates) cannot beat that price.
-/
namespace Frontier
open Arrival Network Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {E : Graph} {h q : ℕ} [Fact q.Prime]

theorem cost (g : Frame E (h+3) 2 (h+3)) (hh : 2 ≤ h) (big : 3 ≤ q)
    (bound : (h+3) * width h ≤ q) :
    achieves (policy q h) E (h+3) (2 - 1/(2*(h:ℝ))) := by
  have p : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have logpos := Real.log_pos (show (1:ℝ) < q by exact_mod_cast (by omega : 1 < q))
  refine ⟨by rw [key_entropy]; positivity, ?_⟩
  intro f b inj
  have d := g.pullback f b inj
  refine ⟨perfect d hh big bound, ?_⟩
  intro i hi
  have e := (strategy d hh (le_refl _)).1.budget i hi
  have lim : (#(play (pull E f) h (h+3) i):ℝ) + 1 ≤ 4*(h:ℝ) := by
    unfold width at e
    exact_mod_cast (show #(play (pull E f) h (h+3) i) + 1 ≤ 4*h by omega)
  apply (load_entropy q h hi).trans
  rw [key_entropy,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ logpos.le
  rw [sub_mul,one_div,inv_mul_cancel₀ (by positivity)]
  linarith

end
end Frontier

namespace OnlineSharing
open Arrival Network Frontier
noncomputable section

/-- Worst-case price for simple degree-two graphs with n ≥ 5 vertices. -/
def graphPrice (n : ℕ) : ℝ := 2 - 1 / (2*(n:ℝ)-6)

theorem graph_upper {n : ℕ} (hn : 5 ≤ n) :
    ∃ D : Policy, ∀ E, Frame E n 2 n → achieves D E n (graphPrice n) := by
  let h := n-3
  have hh : 2 ≤ h := by omega
  obtain ⟨q,le,pr⟩ := Nat.exists_infinite_primes ((h+3) * width h + 3)
  let : Fact q.Prime := ⟨pr⟩
  refine ⟨policy q h, ?_⟩
  have eq : n = h+3 := by omega
  have change_var : graphPrice n = 2 - 1/(2*(h:ℝ)) := by
    rw [graphPrice,eq,Nat.cast_add,Nat.cast_ofNat]
    ring_nf
  rw [change_var,eq]
  exact fun E g ↦ cost g hh (by omega) (by omega)

theorem graph_lower {n : ℕ} (hn : 5 ≤ n) :
    ∃ E, Frame E n 2 n ∧ ∀ D t, achieves D E n t → graphPrice n ≤ t := by
  let m := n-4
  have eq : n = m+4 := by omega
  rw [eq]
  refine ⟨block m,PairBridge.block_frame m, ?_⟩
  intro D t ok
  have self : Fits (block m) (m+4) (block m) (m+4) :=
    ⟨id,fun _ hi ↦ hi,fun _ _ _ _ eq ↦ eq,fun _ _ _ _ ↦ Iff.rfl⟩
  have e : graphPrice (m+4) = barrier m := by
    rw [graphPrice,barrier,Nat.cast_add,Nat.cast_ofNat]
    ring_nf
  exact e.trans_le (price ok self)

/-- The three-group instance class costs strictly more than *all* graphs.
The quantifier over a single common policy on the left is essential. -/
theorem separation {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (∃ D : Policy, ∀ E, Frame E n 2 n → achieves D E n (graphPrice n)) ∧
    (∀ t, ThreeGroups.Common n t → graphPrice n < t) := by
  refine ⟨graph_upper hn, fun t h ↦ ?_⟩
  have cap := ThreeGroups.barrier hn (δ:=2-t) (by simpa using h)
  unfold graphPrice
  linarith only [cap,(universal_cap hn).2]

theorem five_comparison :
    (∃ D : Policy, ∀ E, Frame E 5 2 5 → achieves D E 5 (7/4)) ∧
    (∀ t, ThreeGroups.Common 5 t → 7/4 + 1/68 ≤ t) := by
  have e : graphPrice 5 = 7/4 := by norm_num [graphPrice]
  refine ⟨by rw [←e]; exact graph_upper le_rfl, fun t h ↦ ?_⟩
  linarith only [triple_five h]

end
end OnlineSharing
