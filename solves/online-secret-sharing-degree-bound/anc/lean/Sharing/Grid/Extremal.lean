import Sharing.Grid.Witness

/-! # Regular families with sharp offline cost and nearly maximal online cost
-/
namespace Layered
open Hyper
noncomputable section

/-- For any prescribed uniformity and degree, arbitrarily large connected
linear hypergraphs can be simultaneously worst for the average offline
bound and arbitrarily close to the degree online. Here "linear" describes
intersections of groups. Neither converse assumes linear sharing. -/
theorem extremal {r d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) {ε : ℝ} (pos : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, ∃ _ : NeZero n, N ≤ n ∧ ∃ T : Family n,
      Regular T r d ∧ ExactOffline T d ∧ NearDegree T d ε := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2,by omega⟩
  obtain ⟨m,high⟩ := exists_nat_gt (StarPrefix.pairs (k+2) * ((k+2:ℕ) - (1:ℝ))/ε)
  let h := m + r*(k+2) + 2*r + N
  have hh : 2 ≤ h := by dsimp [h]; omega
  let : NeZero h := ⟨by omega⟩
  have w : Wide r h := ⟨hr,by dsimp [h]; omega⟩
  have ge : h ≤ h^(k+1) := Nat.le_self_pow (by omega) _
  let n := r*h^(k+1)
  have lo := ge.trans (Nat.le_mul_of_pos_left (h^(k+1)) (show 0 < r by omega))
  have hn : 2 ≤ n := hh.trans lo
  let e : Site r k h ≃ Fin n := Fintype.equivFinOfCardEq (site_count r k h)
  have count : m + r*(k+2) ≤ (r-1)*h^(k+1)+2 := by
    have s := ge.trans (Nat.le_mul_of_pos_left (h^(k+1)) (show 0 < r-1 by omega))
    have mlt : m + r*(k+2) ≤ h := by dsimp [h]; omega
    omega
  let nz : NeZero n := ⟨by omega⟩
  have minsize : N ≤ h := by dsimp [h]; omega
  exact ⟨n,nz,minsize.trans lo,grid e,geometry e w,exact_offline e w,
    near e w hn count ((div_lt_iff₀ pos).mp high) pos⟩

end
end Layered
