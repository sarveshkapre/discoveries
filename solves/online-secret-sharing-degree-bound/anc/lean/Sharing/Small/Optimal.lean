import Sharing.Small.Two
import Sharing.Small.Three
import Sharing.Small.Four

/-! # All groups, any perfect policy, up to four positions
-/
namespace ShortTable
open Hyper Finset
noncomputable section

variable {n : ℕ} [NeZero n]

theorem symbols (lo : 2 ≤ n) (hi : n ≤ 4) :
    SymbolBound (n:=n) (fun T ↦ Valid T 2) 2 3 (n-1) 1 := by
  interval_cases n
  · exact Two.result.2
  · exact Three.result.2
  · exact Four.result.2

/-- The converse does not assume linearity, a field, or even a uniform secret. -/
theorem optimal (lo : 2 ≤ n) (hi : n ≤ 4) (t : ℝ) :
    universal n 2 t ↔ 2 - 1 / ((n:ℝ)-1) ≤ t :=
  exact_price lo (symbols lo hi) t

theorem first_saving (lo : 2 ≤ n) (hi : n ≤ 4) :
    SymbolBound (n:=n) (fun T ↦ Valid T 2) 2 3 (n-1) 1 ∧
    ∀ k q, 0 < k → 2 ≤ q →
    SymbolBound (n:=n) (fun T ↦ Valid T 2) 2 q k 1 → n-1 ≤ k := by
  refine ⟨symbols lo hi,fun k q hk hq ok ↦ ?_⟩
  have t := ok.entropy hq hk (by omega)
  have w : universal n 2 (2 - 1 / (k:ℝ)) := by
    simpa only [universal,Nat.cast_one,Nat.cast_ofNat] using t
  have cap := (optimal lo hi _).mp w
  have pos : (2:ℝ) ≤ n := by exact_mod_cast lo
  have le : 1/(k:ℝ) ≤ 1/((n:ℝ)-1) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by linarith)] at le
  have h : n ≤ k+1 := by exact_mod_cast (show (n:ℝ) ≤ k+1 by linarith)
  omega

end
end ShortTable
