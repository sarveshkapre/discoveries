import Forward

/-!
When all proper prefix sums (except the penultimate sum) are nonpositive
and the last coefficient is negative, forward reach is controlled by
the largest negative part, instead of their sum. Two large gaps cannot
belong to the same short window.
-/
open Finset
namespace SignedGreedy
variable {r : Rule} {a : ℕ → ℤ} {n : ℕ} {A Z : ℤ}

/-- As trial distance increases the proposed marks move strictly left.
Find h hits among the first remote rejections. The last one lies no later
than the first of the h recent choices. -/
private theorem old_hit (g : Greedy r a) (hs : r.total = 1)
    (neg : r.u < 0) (ap : 0 < A) (zp : 0 < Z)
    (hg : ∀ i, i < n → gap a i ≤ A*Z)
    (room : r.h*(r.exceptions A+1) ≤ (r.weight+1)*Z)
    (big : 2*((r.weight+1)*Z) < gap a n) :
    ∃ d, d ≤ 2*((r.weight+1)*Z) ∧ r.h ≤ n+1 ∧
      r.mark a (n+1-r.h) (a n+d) ≤ a (n+1-r.h) := by
  let W := (r.weight+1)*Z
  let B := r.exceptions A
  have hp := r.width
  have bp : 1 ≤ B := exceptions_pos r ap
  have hits (k : ℕ) (small : k < r.h) :
      ∃ d, W+k*(B+1) ≤ d ∧ d ≤ W+k*(B+1)+B ∧ r.h ≤ n+1 ∧
        ∃ j, j+k ≤ n ∧ r.mark a (n+1-r.h) (a n+d) = a j := by
    have ks := Int.mul_le_mul_of_nonneg_right
      (show (k : ℤ)+1 ≤ r.h by omega) (show 0 ≤ B+1 by omega)
    have nn := Int.mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ B+1 by omega)
    change (r.h:ℤ)*(B+1) ≤ W at room
    change 2*W < gap a n at big
    induction k with
    | zero =>
      rw [Nat.cast_zero] at ks
      simpa only [Nat.cast_zero,zero_mul,add_zero] using
        trial_hit g hs ap zp hg W le_rfl (by change W+B < gap a n; linarith only [ks,room,big])
    | succ k ih =>
      have q := Int.mul_nonneg (Int.natCast_nonneg k) (show 0 ≤ B+1 by omega)
      obtain ⟨e,_,endE,_,j,hi,hit⟩ := ih (by omega)
        (Int.mul_le_mul_of_nonneg_right (by omega) (by omega)) q
      obtain ⟨d,dl,du,hw,i,_,eq⟩ := trial_hit g hs ap zp hg (W+((k+1:ℕ):ℤ)*(B+1))
        (by change W ≤ _; omega)
        (by change W+((k+1:ℕ):ℤ)*(B+1)+B < gap a n; linarith only [ks,room,big])
      have de : e < d := by push_cast at dl; linarith only [dl,endE]
      have ij : i < j := by
        apply g.mono.lt_iff_lt.mp
        rw [←eq,←hit]
        unfold Rule.mark
        exact add_lt_add_right (mul_lt_mul_of_neg_left (by omega) neg) _
      exact ⟨d,dl,du,hw,i,by omega,eq⟩
  obtain ⟨d,_,du,hw,j,up,hit⟩ := hits (r.h-1) (by omega)
  refine ⟨d,?_,hw,hit.trans_le (g.mono.monotone (show j ≤ n+1-r.h by omega))⟩
  change (r.h:ℤ)*(B+1) ≤ W at room
  change d ≤ 2*W
  rw [show ((r.h-1:ℕ):ℤ) = (r.h:ℤ)-1 by omega] at du
  linarith only [du,room]

private theorem short_span (g : Greedy r a) (hs : r.total = 1)
    (neg : r.u < 0) (sign : ∀ k < r.h-1, r.partialSum k ≤ 0)
    (ap : 0 < A) (zp : 0 < Z)
    (hg : ∀ i, i < n → gap a i ≤ A*Z)
    (room : r.h*(r.exceptions A+1) ≤ (r.weight+1)*Z)
    (i k : ℕ) (small : k ≤ r.h-1) (top : i+k ≤ n) :
    a (i+k) - a i ≤ A*Z + (|r.u|+k)*(2*((r.weight+1)*Z)) := by
  let R := 2*((r.weight+1)*Z)
  have rp : 0 ≤ R := by
    have := Int.mul_pos (by have := r.weight_pos; omega : 0 < r.weight+1) zp
    unfold R; omega
  have az := Int.mul_pos ap zp
  induction k with
  | zero =>
    have extra := Int.mul_nonneg (abs_nonneg r.u) rp
    simp only [Nat.cast_zero,add_zero,sub_self]
    exact add_nonneg az.le extra
  | succ k ih =>
    change a (i+(k+1)) - a i ≤ A*Z+(|r.u|+((k+1:ℕ):ℤ))*R
    have eq : a (i+(k+1)) - a i = a (i+k) - a i + gap a (i+k) := by
      unfold gap; rw [← Nat.add_assoc]; ring
    rw [eq,Nat.cast_add,Nat.cast_one]
    by_cases bound : gap a (i+k) ≤ R
    · have prev := ih (by omega) (by omega)
      change _ ≤ A*Z+(|r.u|+k)*R at prev
      linarith only [prev,bound]
    obtain ⟨d,du,hw,hit⟩ := old_hit g hs neg ap zp
      (fun j hj => hg j (show j < n by omega)) room (n := i+k) (by omega)
    let j := i+k+1-r.h
    have past : a j ≤ a i := g.mono.monotone (by unfold j; omega)
    have part : ∑ v ∈ range (r.h-1), r.partialSum v * gap a (j+v) ≤ 0 :=
      sum_nonpos fun v hv => mul_nonpos_of_nonpos_of_nonneg (sign v (mem_range.mp hv))
        (sub_nonneg.mpr (g.step _).le)
    change r.mark a j (a (i+k)+d) ≤ a j at hit
    rw [mark_by_parts hs,show j+(r.h-1)=i+k by unfold j; omega] at hit
    have term := hg (i+k) (by omega)
    have pay := Int.mul_le_mul_of_nonneg_left (show d ≤ R from du) (abs_nonneg r.u)
    rw [abs_of_neg neg] at pay ⊢
    have extra := Int.mul_nonneg (Int.natCast_nonneg k) rp
    linarith only [past,part,hit,term,pay,extra,rp]

private theorem peak_reach (g : Greedy r a) (hs : r.total = 1)
    (neg : r.u < 0)
    (hyp : ∀ k < r.h-1, 0 ≤ -r.partialSum k ∧ -r.partialSum k < |r.u|)
    (ap : 0 < A) (zp : 0 < Z)
    (hg : ∀ i, i < n → gap a i ≤ A*Z)
    (room : r.h*(r.exceptions A+1) ≤ (r.weight+1)*Z)
    (i : ℕ) (hi : i+r.h ≤ n) :
    r.old a i ≤ a (i+r.h) +
      (|r.u|-1)*(A*Z + (|r.u|+r.h)*(2*((r.weight+1)*Z))) := by
  have tp : 1 ≤ |r.u| := by rw [abs_of_neg neg]; omega
  have hw := r.width
  let m := r.h-1
  have span := short_span g hs neg
    (fun k hk => by have := (hyp k hk).1; omega) ap zp hg room i m le_rfl (by unfold m; omega)
  have room' := Int.mul_le_mul_of_nonneg_right
    (show |r.u| + (m:ℤ) ≤ |r.u| + r.h by unfold m; omega)
    (show 0 ≤ 2*((r.weight+1)*Z) by
      have := Int.mul_pos (by have := r.weight_pos; omega : 0 < r.weight+1) zp; omega)
  have bound : -(∑ k ∈ range m, r.partialSum k * gap a (i+k)) ≤
      (|r.u|-1)*(A*Z + (|r.u|+r.h)*(2*((r.weight+1)*Z))) := by
    apply le_trans (b := (|r.u|-1) * (a (i+m)-a i))
    · have sum : (∑ k ∈ range m, gap a (i+k)) = a (i+m) - a i := by
        simpa only [gap, ← Nat.add_assoc, Nat.add_zero] using sum_range_sub (fun k => a (i+k)) m
      rw [←sum, mul_sum, ←sum_neg_distrib]
      apply sum_le_sum
      intro k hk
      rw [←neg_mul]
      exact Int.mul_le_mul_of_nonneg_right
        (by have := (hyp k (mem_range.mp hk)).2; omega) (sub_nonneg.mpr (g.step _).le)
    · exact Int.mul_le_mul_of_nonneg_left (span.trans (add_le_add_right room' _)) (by omega)
  have endp := g.mono.monotone (show i+m ≤ i+r.h by unfold m; omega)
  have last := mul_nonpos_of_nonpos_of_nonneg neg.le (sub_nonneg.mpr endp)
  rw [Rule.old,mark_by_parts hs]
  unfold m at bound endp last
  linarith only [bound,endp,last]

theorem periodic_of_peak (g : Greedy r a) (hs : r.total = 1)
    (neg : r.u < 0)
    (hyp : ∀ k < r.h-1, 0 ≤ -r.partialSum k ∧ -r.partialSum k < |r.u|) :
    PeriodicGaps a := by
  let t := |r.u|
  let W := r.weight+1
  let P := t + (r.h:ℤ)
  have tp : 1 ≤ t := by have := abs_pos.mpr r.last; unfold t; omega
  have wp : 1 ≤ W := by unfold W; have := r.weight_pos; omega
  have pp : 1 ≤ P := by unfold P; omega
  let scale := 8*t*P*W
  have ap : 0 < scale := Int.mul_pos (Int.mul_pos (by omega) pp) wp
  let B := r.exceptions scale
  have bp : 1 ≤ B := exceptions_pos r ap
  let D := t*(B+1)
  have dp : 1 ≤ D := Int.mul_pos tp (by omega)
  obtain ⟨H,hp,buffer⟩ := Window.buffer g hs dp
  let M := H+D+((r.h:ℤ)+1)*(B+1)+1
  have plus : ((r.h:ℤ)+1)*(B+1) = r.h*(B+1) + (B+1) := by ring
  have pos := Int.mul_nonneg (Int.natCast_nonneg r.h) (show 0 ≤ B+1 by omega)
  have mp : 0 < M := by unfold M; omega
  have wm := Int.mul_le_mul_of_nonneg_right wp mp.le
  have room : r.h*(B+1) ≤ W*M := by unfold M at wm ⊢; omega
  have bm : B ≤ W*M := by unfold M at wm ⊢; omega
  have hm : H < W*M := by unfold M at wm ⊢; omega
  have cost := Int.mul_le_mul_of_nonneg_right tp (show 0 ≤ W*M by omega)
  have left := Int.mul_le_mul_of_nonneg_left bm (show 0 ≤ t by omega)
  have boost := Int.mul_le_mul_of_nonneg_right pp (show 0 ≤ t*(W*M) by omega)
  have scale_eq : scale*M = 8*(P*(t*(W*M))) := by unfold scale; ring
  have full : 8*(W*M) ≤ scale*M := by linarith only [cost,boost,scale_eq]
  have dcap : D ≤ scale*M := (show D ≤ W*M by unfold M at wm ⊢; omega).trans (by omega)
  apply periodic_of_bounded g hs (G := scale*M)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! jump
    obtain ⟨I,J,ij,jn,span,small⟩ := stretch g hs ap mp ih (W*M) (scale*M)
      le_rfl (by change W*M+2*B ≤ scale*M; omega) jump
    let K := (t-1)*(scale*M + P*(2*(W*M)))
    have pr := Int.mul_nonneg (show 0 ≤ P by omega) (show 0 ≤ W*M by omega)
    have kp : 0 ≤ K := Int.mul_nonneg (by omega : 0 ≤ t-1) (by linarith only [pr,full,hm,hp])
    have stop := buffer I J n K ij jn kp small (peak_reach g hs neg hyp ap mp ih room)
      (lt_of_le_of_lt dcap jump)
    change t * (scale*M-W*M-2*B) ≤ a J-a I at span
    unfold K at stop
    linarith only [span,stop,left,boost,scale_eq,pr,hm,hp,cost]

end SignedGreedy
