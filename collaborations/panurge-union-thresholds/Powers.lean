import Layers
import Upper
open Finset
namespace Panurge
lemma power_works (d k : ℕ) (hd : 0 < d) (hk : 2^(2^d)*d ≤ k) :
    Works (2^d+1) k (H (k+d) d + 1) := by
  apply force
  intro M
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have ht : 2^(i+1) < 2^(i+1+1) := by
    rw [pow_succ _ (i+1)]
    have := Nat.two_pow_pos (i+1)
    omega
  rcases M.reduce_rank i hk ht with h|⟨a,b⟩
  · exact h
  · omega

theorem power_exact (d k : ℕ) (hd : 0 < d) (hk : 2^(2^d)*d ≤ k) :
    IsLeast {s | Works (2^d+1) k s} (H (k+d) d+1) :=
  ⟨power_works d k hd hk,fun _ hs => lower (d := d) (u := 0) hs⟩

theorem five (k : ℕ) : IsLeast {s | Works 5 k s} (H (k+2) 2+1) := by
  refine ⟨force (t := 4) ?_,fun _ hs => lower (d := 2) (u := 0) hs⟩
  intro M
  by_cases hn : M.U.card ≤ k+2
  · exact M.bounded _ hn fun _ ha => M.rank_le (by decide) ha
  have h := M.price (empty_subset _) (.inr M.empty)
  have h1 : 0 < (M.G.filter (· ⊆ ∅)).card :=
    card_pos.mpr ⟨∅,mem_filter.mpr ⟨M.empty,Subset.rfl⟩⟩
  rw [card_empty] at h
  have hlow : ∀ A ∈ M.D, A.card ≤ 1 := by
    intro A ha
    have ht := M.rank_le (d := 2) (by decide) ha
    have hb := M.budget ha
    by_contra! bad
    rw [show A.card = 2 by omega] at hb
    omega
  have hbound := M.bounded _ (show M.U.card ≤ k+3 by omega) hlow
  have one := Nat.choose_le_choose 2 (show 2 ≤ k+2 by omega)
  rw [Nat.choose_self] at one
  simp only [H,sum_range_succ,sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right] at hbound ⊢
  omega
#print axioms five
#print axioms power_exact
end Panurge
