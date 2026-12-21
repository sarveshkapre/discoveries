import Finish
import Powers
import Exact
open Finset
namespace Panurge

/-- Explicit sufficient onset. It is intended only to witness eventual equality. -/
def onset (d u : ℕ) := if d = 2 then 0 else
  2^(2^d+u)*d + ∑ v ∈ range (u+1), Scene.start (d-1) v

theorem higher (r u k : ℕ) (hr : 2 ≤ r) (hu : u ≤ r) (hk : onset (r+1) u ≤ k) :
    Works (2^(r+1)+u+1) k (H (k+(r+1)) (r+1)+u+1) := by
  simp only [onset,if_neg (show r+1 ≠ 2 by omega),Nat.add_sub_cancel] at hk
  have ht : 2^(r+1)+u < 2^(r+1+1) := by
    rw [pow_succ _ (r+1)]
    have h := Nat.lt_two_pow_self (n := r+1)
    omega
  apply force
  intro M
  rcases M.reduce_rank r (by omega) ht with h|⟨lt,bd⟩
  · omega
  let v := M.U.card - (k+(r+1))
  have hv : v ≤ u := by unfold v; omega
  have hs : Scene.start r v ≤ ∑ i ∈ range (u+1), Scene.start r i :=
    single_le_sum (f := Scene.start r) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : v < u+1))
  by_contra! bad
  let S : Scene r u v := {
    k := k
    m := M
    room := by unfold v; omega
    slack := hu
    positive := by unfold v; omega
    small := hv
    rank := fun _ ha => M.rank_le ht ha
    large := by rw [M.card_eq]; exact bad
  }
  exact S.no_large hr (show Scene.start r v ≤ k by omega)

/-- The complete threshold on finite union-closed families of finite sets of naturals.
The conclusion says the displayed value works and no smaller value works. -/
theorem exact_threshold (d u k : ℕ) (hd : 2 ≤ d) (hu : u < d) (hk : onset d u ≤ k) :
    IsLeast {s | Works (2^d+u+1) k s} (H (k+d) d+u+1) := by
  by_cases he : d = 2
  · subst d
    rcases (by omega : u = 0 ∨ u = 1) with rfl|rfl
    · exact five k
    · refine ⟨?_,fun _ h => lower (d := 2) (u := 1) h⟩
      rw [H_two]
      exact six_works k
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact ⟨higher r u k (by omega) (by omega) hk,fun _ h => lower (d := r+1) (u := u) h⟩

theorem eventual (d u : ℕ) (hd : 2 ≤ d) (hu : u < d) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, IsLeast {s | Works (2^d+u+1) k s}
      ((∑ i ∈ range (d+1), (k+d).choose i) + u + 1) :=
  ⟨onset d u,fun k hk => exact_threshold d u k hd hu hk⟩

#print axioms exact_threshold
#print axioms eventual
#print axioms six
#check exact_threshold
#check eventual
#check six
end Panurge
