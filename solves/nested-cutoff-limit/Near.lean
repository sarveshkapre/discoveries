import Far

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

def near (w n k : ℝ) :=
  (w+2)*n^4 + 3*(k-n)*n^3 + (4*w-1)*|k-n| * n^3 + (k-n)^2*n^2

def res (w m x : ℝ) := near w m x - 2*x*m^3

variable {w c n k t x m : ℝ}

lemma near_flip (w n k : ℝ) :
    near w n k = 6*(k-n)*n^3 + near w n (2*n-k) := by
  unfold near
  rw [show 2*n-k-n = -(k-n) by ring, abs_neg]; ring

lemma res_up (hw : 2765/10000 ≤ w) (h : 0 ≤ m) (a : m ≤ t) (b : t ≤ x) :
    res w m x ≤ res w t x := by
  unfold res near
  rw [abs_of_nonneg (sub_nonneg.mpr (a.trans b)),abs_of_nonneg (sub_nonneg.mpr b)]
  obtain ⟨q,hq,rfl⟩ := exists_nonneg_add_of_le hw
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le a
  obtain ⟨l,hl,rfl⟩ := exists_nonneg_add_of_le b
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma res_down (hw : 2765/10000 ≤ w) (h : 0 ≤ x) (b : x ≤ m) (a : m ≤ t) :
    res w m x ≤ res w t x := by
  unfold res near
  rw [abs_of_nonpos (sub_nonpos.mpr b),abs_of_nonpos (sub_nonpos.mpr (b.trans a))]
  obtain ⟨q,hq,rfl⟩ := exists_nonneg_add_of_le hw
  obtain ⟨l,hl,rfl⟩ := exists_nonneg_add_of_le b
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le a
  apply sub_nonneg.mp
  apply le_trans (show 0 ≤ x*j*(x-j-l)^2/25 by positivity)
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma res_mono (hw : 2765/10000 ≤ w) (hx : 0 ≤ x) (h : 0 ≤ m) (a : m ≤ t) :
    res w m x ≤ res w t x := by
  rcases le_total t x with b|b
  · exact res_up hw h a b
  rcases le_total x m with e|e
  · exact res_down hw hx e a
  exact (res_up hw h e le_rfl).trans (res_down hw hx le_rfl b)

lemma res_free (hw : 2765/10000 ≤ w) (hx : 0 ≤ x) : x^4/8 ≤ res w (x/2) x := by
  unfold res near
  rw [abs_of_nonneg (show 0 ≤ x-x/2 by linarith)]
  obtain ⟨q,hq,rfl⟩ := exists_nonneg_add_of_le hw
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma near_far (hw : 2765/10000 ≤ w) (hc : c ≤ 289/1000) (hk : 0 ≤ k)
    (hs : 50*k ≤ 47*n) : low c n k ≤ near w n k := by
  have l := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ k^4 by positivity)
  have e : low (289/1000) n k ≤ near w n k := by
    unfold near low
    rw [abs_of_nonpos (show k-n ≤ 0 by linarith)]
    obtain ⟨q,hq,rfl⟩ := exists_nonneg_add_of_le hw
    obtain ⟨b,hb,rfl⟩ := exists_nonneg_add_of_le (show 50*k/47 ≤ n by linarith)
    apply sub_nonneg.mp
    ring_nf
    positivity
  unfold low at *
  linarith only [l,e]

lemma large (hw : 2765/10000 ≤ w) (hn : 0 ≤ n)
    (ht : t ≤ n) (hb : 9*n ≤ 10*t) (hk : 9*n ≤ 10*k) :
    base n k t + res w t (2*t-k) ≤ near w n k := by
  obtain ⟨q,hq,rfl⟩ := exists_nonneg_add_of_le hw
  unfold res near base
  rcases le_total n k with e|e
  · rw [abs_of_nonpos (show 2*t-k-t ≤ 0 by linarith),abs_of_nonneg (sub_nonneg.mpr e)]
    obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le e
    obtain ⟨b,hb',rfl⟩ := exists_nonneg_add_of_le ht
    obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le (show 9*b ≤ t by linarith)
    apply sub_nonneg.mp
    ring_nf
    positivity
  rw [abs_of_nonpos (sub_nonpos.mpr e)]
  rcases le_total t k with f|f
  · rw [abs_of_nonpos (show 2*t-k-t ≤ 0 by linarith)]
    obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le f
    obtain ⟨b,hb',rfl⟩ := exists_nonneg_add_of_le e
    obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le (show 9*(a+b) ≤ t by linarith)
    apply sub_nonneg.mp
    ring_nf
    positivity
  rw [abs_of_nonneg (show 0 ≤ 2*t-k-t by linarith)]
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le f
  obtain ⟨b,hb',rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le (show 9*(a+b) ≤ k by linarith)
  apply sub_nonneg.mp
  ring_nf
  positivity

end
end NestedCut.Unequal.Sharp
