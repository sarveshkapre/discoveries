import Unique
import Reverse

/-! Suffix accounting and sharp bounds for the area of the missing part of a witness. -/
namespace WitnessDescent.Reverse
open Finset
open scoped Classical
noncomputable section

variable {u : ℕ → ℤ} {N s t : ℕ} {q : ℤ}

def dropAt (u : ℕ → ℤ) (i : ℕ) : ℤ := if u (i+1) = u i - 1 then 1 else 0
def lossAt (u : ℕ → ℤ) (i : ℕ) : ℤ := if u (i+1) = u i + 1 ∧ ¬Rise u i then 1 else 0
def D (u : ℕ → ℤ) (s t : ℕ) := ∑ i ∈ Ico s t, dropAt u i

def credit (q : ℤ) (u : ℕ → ℤ) (s N : ℕ) := q * (u N - u s) - D u s N

lemma front (f : ℕ → ℤ) (hs : s < t) :
    ∑ i ∈ Ico s t, f i = f s + ∑ i ∈ Ico (s+1) t, f i := by
  rw [← sum_Ico_consecutive f (Nat.le_succ s) hs]
  simp

lemma credit_step (hs : s < N) :
    credit q u s N = credit q u (s+1) N + q*(u (s+1)-u s) - dropAt u s := by
  unfold credit D
  rw [front _ hs]
  ring

/-- With b down-steps, z net drop and area a relative to the starting height,
the two extremal orders put every step of one kind before the other kind. -/
theorem envelope (h : UnitWalk u N) (hst : s ≤ t) (ht : t ≤ N) :
    let z := u s - u t
    let a := ∑ i ∈ Ico s t, (u i - u s)
    let b := D u s t
    0 ≤ b ∧ z ≤ b ∧ z*(z+1) - 2*a ≤ 2*b*b ∧ 2*a + z*(z-1) ≤ 2*(b-z)*(b-z) := by
  induction t with
  | zero => have : s = 0 := by omega
            simp [this,D]
  | succ t ih =>
    by_cases he : s = t+1
    · simp [he,D]
    have hst' : s ≤ t := by omega
    obtain ⟨p1,p2,p3,p4⟩ := ih hst' (by omega)
    have hd : D u s (t+1) = D u s t + dropAt u t := sum_Ico_succ_top hst' _
    dsimp only
    rw [hd, sum_Ico_succ_top hst']
    rcases h t ht with hu | hd'
    · rw [hu,show dropAt u t = 0 by simp [dropAt,hu]; omega]
      refine ⟨by omega,by omega,?_,?_⟩ <;> linarith
    · rw [hd',show dropAt u t = 1 by simp [dropAt,hd']]
      refine ⟨by omega,by omega,?_,?_⟩ <;> linarith

end
end WitnessDescent.Reverse
