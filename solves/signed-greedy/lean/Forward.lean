import Backward
import Quiet
import Trials

/-!
For a sum-one rule, a counterexample needs enough forward reach from
the gaps preceding the proposed endpoint. The estimate holds for both
signs of the final coefficient. No compactness or limiting sequence is
needed.
-/
open Finset
namespace SignedGreedy
variable {r : Rule} {a : ℕ → ℤ} {n : ℕ} {A Z : ℤ}

/-- Sum of the negative parts of the prefix sums, ending two positions
before the last coefficient. The last gap is treated separately. -/
def Rule.fwdCost (r : Rule) : ℤ :=
  ∑ k ∈ range (r.h-1), max (-r.partialSum k) 0

theorem fwd_nonneg (r : Rule) : 0 ≤ r.fwdCost :=
  sum_nonneg fun _ _ => le_max_right _ _

private theorem short_reach (g : Greedy r a) (hs : r.total = 1)
    (hg : ∀ i, i < n → gap a i ≤ A*Z) (i : ℕ) (hi : i+r.h ≤ n) :
    r.old a i ≤ a (i+r.h) + r.fwdCost*(A*Z) + |r.u| * gap a (i+(r.h-1)) := by
  have h := r.width
  let q := i+(r.h-1)
  have past (k) : 0 < gap a k := sub_pos.mpr (g.step k)
  have span : -(∑ k ∈ range (r.h-1), r.partialSum k * gap a (i+k)) ≤
      r.fwdCost*(A*Z) := by
    unfold Rule.fwdCost
    rw [← sum_neg_distrib,sum_mul]
    apply sum_le_sum
    intro k hk
    rw [← neg_mul]
    exact mul_le_mul (le_max_left _ _) (hg _ (by have := mem_range.mp hk; omega))
      (past _).le (le_max_right _ _)
  have last : r.u * gap a q ≤ |r.u| * gap a q :=
    Int.mul_le_mul_of_nonneg_right (le_abs_self _) (past q).le
  have fin := past q
  unfold gap q at last fin
  rw [show i+(r.h-1)+1=i+r.h by omega] at last fin
  unfold Rule.old
  rw [mark_by_parts hs,gap,show i+(r.h-1)+1=i+r.h by omega]
  linarith only [last,fin,span]

/-- For a long accepted gap, look just before its endpoint. Some trial
there marks a past choice. Moving to the accepted point changes that
mark by at most the slope times the short distance remaining. -/
theorem mark_reach (g : Greedy r a) (hs : r.total = 1)
    (ap : 0 < A) (zp : 0 < Z) (hg : ∀ i, i < n → gap a i ≤ A*Z)
    (room : r.exceptions A + 1 ≤ (r.weight+1)*Z)
    (i : ℕ) (hi : i+r.h ≤ n) :
    r.old a i ≤ a (i+r.h) + (r.fwdCost*(A*Z) + |r.u| * (2*((r.weight+1)*Z))) := by
  let q := i+(r.h-1)
  have w := r.width
  have endq : q+1 = i+r.h := by unfold q; omega
  by_cases small : gap a q ≤ 2*((r.weight+1)*Z)
  · have localbd := short_reach g hs hg i hi
    have ext := Int.mul_le_mul_of_nonneg_left small (abs_nonneg r.u)
    unfold q at ext
    linarith only [localbd,ext]
  let l := gap a q-r.exceptions A-1
  obtain ⟨d,dl,du,_,j,jq,hit⟩ :=
    trial_hit g hs ap zp (n := q) (fun k hk => hg k (by omega)) l
      (by unfold l; omega) (by unfold l; omega)
  rw [endq,Nat.add_sub_cancel] at hit
  have dj := g.mono.monotone jq
  have δ : 0 ≤ gap a q - d := by unfold l at du; omega
  have newmark : r.old a i = a j + r.u * (gap a q-d) := by
    rw [← hit]
    unfold gap
    rw [endq]
    unfold Rule.old Rule.mark
    ring
  have slope := Int.mul_le_mul_of_nonneg_right (le_abs_self r.u) δ
  have rem := Int.mul_le_mul_of_nonneg_left
    (show gap a q-d ≤ 2*((r.weight+1)*Z) by unfold l at dl; omega) (abs_nonneg r.u)
  have nonneg := Int.mul_nonneg (fwd_nonneg r) (Int.mul_pos ap zp).le
  have step := g.step q
  rw [endq] at step
  linarith only [newmark,slope,rem,nonneg,step,dj]

/-- A forward coefficient budget below the final stride forces bounded
gaps. The constants are deliberately generous. -/
theorem bounded_of_forward (g : Greedy r a) (hs : r.total = 1)
    (hf : r.fwdCost < |r.u|) : ∃ G : ℤ, ∀ n, gap a n ≤ G := by
  let t := |r.u|
  let W := r.weight+1
  have tp : 1 ≤ t := by have := abs_pos.mpr r.last; unfold t; omega
  have wp : 1 ≤ W := by unfold W; have := r.weight_pos; omega
  let scale := 8*t*W
  have ap : 0 < scale := Int.mul_pos (by omega) (by omega)
  let B := r.exceptions scale
  have bp : 1 ≤ B := exceptions_pos r ap
  let D := t*(B+1)
  have dp : 1 ≤ D := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ B+1) (by omega : 0 ≤ t)
    unfold D; omega
  obtain ⟨H,hp,buffer⟩ := Window.buffer g hs dp
  let M := H+B+D+1
  have mp : 0 < M := by unfold M; omega
  have room : B+1 ≤ W*M := by
    have := Int.mul_le_mul_of_nonneg_right wp mp.le
    unfold M at *
    omega
  have extra : H < t*(W*M) := by
    have := Int.mul_le_mul_of_nonneg_right wp mp.le
    have := Int.mul_le_mul_of_nonneg_right tp (by omega : 0 ≤ W*M)
    unfold M at *
    omega
  have scale_eq : scale*M = 8*(t*(W*M)) := by unfold scale; ring
  have full : 8*(W*M) ≤ scale*M := by
    have := Int.mul_le_mul_of_nonneg_right tp (by omega : 0 ≤ W*M)
    linarith only [this,scale_eq]
  have dcap : D ≤ scale*M := by
    have := Int.mul_le_mul_of_nonneg_left room (by omega : 0 ≤ t)
    unfold D
    linarith only [this,scale_eq,extra,hp]
  refine ⟨scale*M, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! jump
    obtain ⟨I,J,ij,jn,span,small⟩ := stretch g hs ap mp ih (W*M) (scale*M)
      le_rfl (by change W*M+2*B ≤ scale*M; omega) jump
    let K := r.fwdCost*(scale*M)+t*(2*(W*M))
    have kp : 0 ≤ K := add_nonneg
      (Int.mul_nonneg (fwd_nonneg r) (Int.mul_pos ap mp).le)
      (Int.mul_nonneg (by omega) (by omega))
    have stop := buffer I J n K ij jn kp small (mark_reach g hs ap mp ih room)
      (lt_of_le_of_lt dcap jump)
    have spare := Int.mul_le_mul_of_nonneg_right
      (show r.fwdCost+1 ≤ t by unfold t; omega) (Int.mul_pos ap mp).le
    have pad := Int.mul_le_mul_of_nonneg_left room (by omega : 0 ≤ t)
    change t * (scale*M-W*M-2*B) ≤ a J-a I at span
    unfold K at stop
    linarith only [span,stop,spare,pad,scale_eq,extra,hp,tp]

theorem periodic_of_forward (g : Greedy r a) (hs : r.total = 1)
    (hf : r.fwdCost < |r.u|) : PeriodicGaps a := by
  obtain ⟨_,bound⟩ := bounded_of_forward g hs hf
  exact periodic_of_bounded g hs bound

end SignedGreedy
