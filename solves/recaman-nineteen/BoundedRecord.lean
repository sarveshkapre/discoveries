import GuideProof

namespace WitnessDescent.Reverse.Joint
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {s a i j t N : ℕ} {q b z v g d cap : ℤ} {x y : Query}
variable {cs : List Cell} {ds : List Query}

theorem bounded_record {fuel : ℕ} {tape : ByteArray}
    (h : UnitWalk u N) (hf : Forced u N) (hu : u 0 ≤ 0)
    (hq : 0 < q) (cert : verified q cap fuel tape = true) :
    q*(u N-1) ≤ D u 0 N+cap := by
  by_contra! bad
  have ex : ∃ n, D u 0 n + cap < q*(u n-1) := ⟨N,bad⟩
  let n := Nat.find ex
  have hn : n ≤ N := Nat.find_min' ex bad
  have hv : D u 0 n + cap < q*(u n-1) := Nat.find_spec ex
  have hst : ∀ j < n, 0 < credit q u j n := by
    intro j hj
    have h1 : ¬ D u 0 j + cap < q*(u j-1) := Nat.find_min ex hj
    have h2 : D u 0 j + D u j n = D u 0 n := sum_Ico_consecutive _ (by omega) hj.le
    unfold credit
    linarith
  have high : ∀ j ≤ n, credit q u j n ≤ cap → 2 ≤ u j := by
    intro j hj bound
    have h2 : D u 0 j + D u j n = D u 0 n := sum_Ico_consecutive _ (by omega) hj
    have pos : 0 ≤ D u 0 j := by
      unfold D
      exact sum_nonneg fun i _ => by unfold dropAt; split <;> decide
    by_contra! lo
    have e := mul_nonpos_of_nonneg_of_nonpos hq.le (show u j-1 ≤ 0 by omega)
    unfold credit at bound
    linarith
  have hw : UnitWalk u n := fun j hj => h j (hj.trans_le hn)
  have hf' : Forced u n := fun j hj => hf j (hj.trans_le hn)
  have no := cannot_close hw hf' hq hst high hu tape (.nil : Good q u n n n [])
    (ds:=[]) (by simp [Forbid]) le_rfl (by intros;omega) fuel 0
  rw [show credit q u n n = 0 by simp [credit,D]] at no
  simp [verified,no] at cert

end
end WitnessDescent.Reverse.Joint
