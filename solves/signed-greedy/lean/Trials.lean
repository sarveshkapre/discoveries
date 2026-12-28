import Residue

/-!
At scale G = A Z, the number of earlier blocks able to mark a trial
at distance at least (weight+1) Z depends on A and the rule, not on Z.
This makes the estimate usable in a finite-state argument.
-/
open Finset
namespace SignedGreedy

variable {r : Rule} {a : ℕ → ℤ} {n : ℕ} {A Z : ℤ}

def Rule.exceptions (r : Rule) (A : ℤ) : ℤ :=
  r.h * ((r.weight+1)*r.h*A + 1) + 1

theorem exceptions_pos (r : Rule) (apos : 0 < A) : 1 ≤ r.exceptions A := by
  have hw := r.weight_pos
  have hh := Int.natCast_nonneg r.h
  have h := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ r.weight+1 by omega) hh) apos.le
  unfold Rule.exceptions
  have := Int.mul_nonneg hh (show 0 ≤ (r.weight+1)*r.h*A+1 by omega)
  omega

private theorem few_old (g : Greedy r a) (hs : r.total = 1) (apos : 0 < A)
    (zp : 0 < Z) (hg : ∀ i, i < n → gap a i ≤ A*Z)
    (s : Finset ℕ) (loc : ∀ i ∈ s, i+r.h ≤ n ∧ a n + (r.weight+1)*Z ≤ r.old a i) :
    (s.card : ℤ) + 1 ≤ r.exceptions A := by
  let E := (r.weight+1)*r.h*A
  have hh := Int.natCast_nonneg r.h
  have wp : 0 < r.weight+1 := by have := r.weight_pos; omega
  have ep : 0 ≤ E := Int.mul_nonneg (Int.mul_nonneg wp.le hh) apos.le
  have lower (i) (hi : i ∈ s) : a n + (r.weight+1)*Z ≤
      a i + (r.weight+1)*(a (i+r.h)-a i) := by
    have err := Rule.old_deviation g i hs.ge
    rw [hs, one_mul, abs_le] at err
    linarith only [err.2,(loc i hi).2]
  have pk := pack s a r.h Z (a n-E*Z) (a n) r.width zp.le
    (by have := Int.mul_nonneg ep zp.le; omega)
    (by
      intro i hi
      have hn := (loc i hi).1
      refine ⟨?_,g.mono.monotone (by omega)⟩
      have sp := Int.mul_le_mul_of_nonneg_left (upper_span hg i r.h hn) wp.le
      unfold E
      linarith only [sp, lower i hi, Int.mul_pos wp zp])
    (by
      intro i hi j _ ij
      apply le_trans _ (g.mono.monotone ij)
      have mono := g.mono.monotone (show i ≤ n by have := (loc i hi).1; omega)
      have off : Z ≤ a (i+r.h)-a i := by
        apply Int.le_of_mul_le_mul_left _ wp
        linarith only [mono,lower i hi]
      omega)
  apply Int.le_of_mul_le_mul_right _ zp
  change _ ≤ ((r.h:ℤ)*(E+1)+1)*Z
  linarith only [pk]

/-- Every sufficiently long group of remote failures includes a new
mark on an earlier choice. No condition on the sign of u is needed. -/
theorem trial_hit (g : Greedy r a) (hs : r.total = 1)
    (apos : 0 < A) (zp : 0 < Z) (hg : ∀ i, i < n → gap a i ≤ A*Z)
    (l : ℤ) (start : (r.weight+1)*Z ≤ l) (stop : l + r.exceptions A < gap a n) :
    ∃ d, l ≤ d ∧ d ≤ l+r.exceptions A ∧ r.h ≤ n+1 ∧
      ∃ j ≤ n, r.mark a (n+1-r.h) (a n+d) = a j := by
  let s := (range n).filter fun i => i+r.h ≤ n ∧ a n+(r.weight+1)*Z ≤ r.old a i
  have cnt := few_old g hs apos zp hg s (fun _ h => (mem_filter.mp h).2)
  let B := r.exceptions A
  have bp : 1 ≤ B := exceptions_pos r apos
  have lp : 0 < l := (Int.mul_pos (by have := r.weight_pos; omega : 0 < r.weight+1)
    zp).trans_le start
  let f := fun d => r.mark a (n+1-r.h) (a n+d)
  obtain ⟨e, alone⟩ : ∃ e : ℤ, ∀ d, r.h ≤ n+1 → f d = a n+d → d=e := by
    by_cases h : ∃ e, r.h ≤ n+1 ∧ f e = a n+e
    · obtain ⟨e,hw,he⟩ := h
      exact ⟨e,fun d _ hd => by have := unique_self g hw hd he; omega⟩
    · exact ⟨0,fun d hw hd => False.elim (h ⟨d,hw,hd⟩)⟩
  by_contra! fail
  have sub : Icc l (l+B) ⊆ insert e (s.image (fun i => r.old a i - a n)) := by
    intro d hd
    obtain ⟨dl,du⟩ := mem_Icc.mp hd
    by_cases eq : d=e
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert.mpr
    right
    apply mem_image.mpr
    by_contra! miss
    have ok : r.Allowed a n (a n+d) := by
      constructor
      · intro i hi hit
        have := r.width
        have hin : i ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),hi,by omega⟩
        exact miss i hin (by omega)
      · intro hw
        exact ⟨fun h => eq (alone d hw h),fail d dl du hw⟩
    have := g.least n (a n+d) (by omega) ok
    unfold B at du
    unfold gap at stop
    omega
  have hc := Int.ofNat_le.mpr ((card_le_card sub).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)))
  rw [Int.card_Icc_of_le _ _ (by omega),Nat.cast_add,Nat.cast_one] at hc
  unfold B at hc
  omega

/-- A progression with at most B consecutive failures yields an
interval of small gaps in the chosen set. -/
theorem dense_interval (g : Greedy r a) {t B l u z : ℤ} (tp : 0 < t)
    (bp : 0 ≤ B) (len : l+2*B ≤ u)
    (hit : ∀ d, l ≤ d → d+B ≤ u →
      ∃ v, d ≤ v ∧ v ≤ d+B ∧ ∃ j ≤ n, a j = z+t*v) :
    ∃ I J, I ≤ J ∧ J ≤ n ∧ t*(u-l-2*B) ≤ a J-a I ∧
      ∀ k, I ≤ k → k < J → gap a k ≤ t*(B+1) := by
  obtain ⟨p,pl,pu,I,_,first⟩ := hit l le_rfl (by omega)
  obtain ⟨q,ql,qu,J,jn,last⟩ := hit (u-B) (by omega) (by omega)
  have span := Int.mul_le_mul_of_nonneg_left
    (show u-l-2*B ≤ q-p by omega) tp.le
  have ij : I ≤ J := by
    by_contra! hi
    have lt := g.mono hi
    have p0 := Int.mul_le_mul_of_nonneg_left (show p ≤ q by omega) tp.le
    omega
  refine ⟨I,J,ij,jn,by linarith only [span,first,last],?_⟩
  intro k ik kj
  have low := g.mono.monotone ik
  have high := g.mono.monotone (show k+1 ≤ J by omega)
  let d := (a k-z)/t+1
  have prev : z+t*(d-1) ≤ a k := by
    unfold d
    rw [add_sub_cancel_right,mul_comm]
    have := Int.ediv_mul_le (a k-z) tp.ne'
    omega
  have after : a k < z+t*d := by
    rw [mul_comm]
    have := Int.lt_ediv_add_one_mul_self (a k-z) tp
    unfold d
    omega
  have dl : l ≤ d := by
    apply Int.le_of_mul_le_mul_left _ tp
    have := Int.mul_le_mul_of_nonneg_left pl tp.le
    omega
  by_contra! big
  unfold gap at big
  have below : z+t*(d+B) < a (k+1) := by linarith only [big,prev]
  have du : d+B ≤ u := by
    have le : d+B ≤ q := by apply Int.le_of_mul_le_mul_left _ tp; omega
    omega
  obtain ⟨v,vl,vu,j,_,val⟩ := hit d dl du
  rcases lt_or_ge k j with hj|hj
  · have := g.mono.monotone (show k+1 ≤ j by omega)
    have := Int.mul_le_mul_of_nonneg_left vu tp.le
    omega
  · have := g.mono.monotone hj
    have := Int.mul_le_mul_of_nonneg_left vl tp.le
    omega

/-- The direction of the progression can be reversed when u is negative. -/
theorem stretch (g : Greedy r a) (hs : r.total = 1) (apos : 0 < A)
    (zp : 0 < Z) (hg : ∀ i, i < n → gap a i ≤ A*Z) (l b : ℤ)
    (lo : (r.weight+1)*Z ≤ l) (len : l+2*r.exceptions A ≤ b)
    (over : b < gap a n) :
    ∃ I J, I ≤ J ∧ J ≤ n ∧ |r.u| * (b-l-2*r.exceptions A) ≤ a J-a I ∧
      ∀ k, I ≤ k → k < J → gap a k ≤ |r.u| * (r.exceptions A+1) := by
  have bp : 0 ≤ r.exceptions A := by have := exceptions_pos r apos; omega
  let f := r.mark a (n+1-r.h)
  rcases lt_or_gt_of_ne r.last with neg|pos
  · rw [abs_of_neg neg]
    apply dense_interval (n := n) g (neg_pos.mpr neg) bp len
      (z := f (a n+b+l))
    intro d ld db
    obtain ⟨x,xl,xh,_,j,jn,e⟩ := trial_hit g hs apos zp hg
      (b+l-d-r.exceptions A) (by omega) (by omega)
    refine ⟨b+l-x,by omega,by omega,j,jn,?_⟩
    rw [← e]
    unfold f Rule.mark
    ring
  · rw [abs_of_pos pos]
    apply dense_interval (n := n) g pos bp len (z := f (a n))
    intro d ld db
    obtain ⟨x,xl,xh,_,j,jn,e⟩ := trial_hit g hs apos zp hg d (by omega) (by omega)
    refine ⟨x,xl,xh,j,jn,?_⟩
    rw [← e]
    unfold f Rule.mark
    ring

end SignedGreedy
