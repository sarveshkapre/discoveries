module

public import Period

@[expose] public section

namespace Strip.Build
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {v w p q r : List ℤ} {l h : ℤ} {m : ℕ}

lemma ok_high : Ok high := by simp [Ok,high]
lemma ok_low : Ok low := by simp [Ok,low]
lemma ok_pos : Ok [1] := by simp [Ok]
lemma ok_neg : Ok [-1] := by simp [Ok]
lemma high_fit : Fits 0 1 high :=
  push (by decide) (by decide) 1 (push (by decide) (by decide) (-1) (nil (by decide) (by decide)))
lemma low_fit : Fits (-1) 0 low :=
  push (by decide) (by decide) (-1) (push (by decide) (by decide) 1 (nil (by decide) (by decide)))
lemma seed_fit (n : ℕ) : Fits (-1) 1 (seed n) := by
  apply fit (widen (by decide) le_rfl (rep_fit hs high_fit _))
  rw [rep_sum hs,sub_zero,sub_zero]
  exact widen le_rfl (by decide) (rep_fit ls low_fit _)
lemma top_fit (n : ℕ) : Fits 0 2 (top n) := by
  unfold top
  apply fit
  · apply fit
    · exact push (by decide) (by decide) 1 (nil (by decide) (by decide))
    simp only [List.sum_singleton]
    exact widen (by decide) (by decide) (rep_fit hs high_fit _)
  simp only [List.sum_append,List.sum_singleton,rep_sum hs]
  exact push (by decide) (by decide) (-1) (nil (by decide) (by decide))

def Depth (k : ℕ) (w : Word) := Fits (- (k:ℤ)-1) 2 w
lemma below {k : ℕ} (e : Neutral w) (f : Depth k w) :
    Depth (k+1) (bottom w) := by
  unfold Depth bottom
  apply fit
  · apply fit
    · exact push (by omega) (by omega) (-1) (nil (by omega) (by omega))
    simp only [List.sum_singleton]
    exact widen (by omega) (by omega) (rep_fit e.1 f _)
  simp only [List.sum_append,List.sum_singleton,rep_sum e.1]
  exact push (by omega) (by omega) 1 (nil (by omega) (by omega))

lemma built_fit {k : ℕ} (e : Neutral w) (f : Depth k w) (m : ℕ) :
    Depth (k+1) (layer w m) := by
  unfold Depth layer
  apply fit (widen (by omega) (by omega) (seed_fit _))
  rw [(seed_neutral _).1,sub_zero,sub_zero]
  apply rep_fit (neutral e).1
  unfold period
  apply fit (widen (by omega) le_rfl (top_fit _))
  have z : (top w.length).sum=0 := by simp [top]
  rw [z,sub_zero,sub_zero]
  exact below e f

lemma built_ok (f : Ok w) (m : ℕ) : Ok (layer w m) :=
  both (both (rep_ok ok_high _) (rep_ok ok_low _))
    (rep_ok (both (both (both ok_pos (rep_ok ok_high _)) ok_neg)
        (both (both ok_neg (rep_ok f _)) ok_pos)) _)

end
end Strip.Build
