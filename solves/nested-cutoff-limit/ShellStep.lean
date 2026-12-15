import Middle

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

variable {r c u w n k t x m v : ℝ}

structure Safe (c w n k v : ℝ) : Prop where
  left : k ≤ n → v ≤ low c n k
  right : n ≤ k → v ≤ high c n k
  close : v ≤ near w n k

lemma Safe.reflect (g : Safe c w n (2*n-k) v) :
    Safe c w n k (6*(k-n)*n^3+v) := by
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · have e := g.right (by linarith)
    unfold high low at *
    linarith only [e]
  · exact add_le_add (le_refl _) (g.left (by linarith))
  rw [near_flip w n k]
  exact add_le_add (le_refl _) g.close

lemma Safe.zero : Safe c w 0 0 0 := by
  constructor <;> simp [high,low,near]

lemma close_neg (hw : 2765/10000 ≤ w) (hk : 0 ≤ k) (hkn : k ≤ 2*n) (t : ℝ) :
    base n k t - 2*(2*t-k)*t^3 ≤ near w n k := by
  have hn : 0 ≤ n := by linarith
  have hd : 0 ≤ n^2-(k-n)^2 := by nlinarith [mul_nonneg hk (sub_nonneg.mpr hkn)]
  have a : 0 ≤ 4*w-1 := by linarith
  let d := k-n
  let z := 2*t-n
  have e : 16*(near w n k - (base n k t - 2*(2*t-k)*t^3)) =
      4*(4*w-1)*n^4+16*(4*w-1)*|k-n| * n^3+12*(d-z)^2*n^2+12*(z^2-d*z)^2+
        4*d^2*n^2+12*z^2*(n^2-(k-n)^2) := by unfold d z near base; ring
  have g : 0 ≤ 16*(near w n k - (base n k t - 2*(2*t-k)*t^3)) := by
    rw [e]; positivity
  linarith

lemma safe_neg (o : Opt r c) (h : Top c u) (hk : 0 ≤ k) (hkn : k ≤ 2*n)
    (ht : 0 ≤ t) (htn : t ≤ n) (hx : 2*t ≤ k)
    (hv : v ≤ -2*(2*t-k)*t^3) :
    Safe c (amt c u) n k (base n k t+v) := by
  constructor
  · intro l; linarith only [hv,neg_low o ht (show t ≤ k by linarith) l]
  · intro g; linarith only [hv,neg_high o ht htn hx g hkn]
  · linarith only [hv,close_neg (amt_lo h) hk hkn t]

lemma safe_pos (o : Opt r c) (h : Top c u) (hn : 0 < n) (hk : 0 ≤ k)
    (hkn : k ≤ 2*n) (ht : 0 ≤ t) (htn : t ≤ n) (hx : k ≤ 2*t)
    (hc : v ≤ c*(2*t-k)^4) (hw : k ≤ t → v ≤ wide c t (2*t-k))
    (hy : v ≤ res (amt c u) t (2*t-k)) :
    Safe c (amt c u) n k (base n k t+v) := by
  have left : k ≤ n → base n k t+v ≤ low c n k := by
    intro l
    rcases le_total t k with e|e
    · exact (add_le_add (le_refl _) hc).trans (core o ht e l)
    exact (add_le_add (le_refl _) (hw e)).trans (pos_low htn e hk)
  have right : n ≤ k → base n k t+v ≤ high c n k :=
    fun g => (add_le_add (le_refl _) hc).trans (pos_high o htn hx g)
  refine ⟨left,right,?_⟩
  by_cases z : |k-n| ≤ 6/100*n
  · rcases le_total (10*t) (9*n) with e|e
    · exact (add_le_add (le_refl _) hc).trans (middle o h hn e hx z)
    exact (add_le_add (le_refl _) hy).trans (large (amt_lo h) hn.le htn e
      (by linarith [(abs_le.mp z).1]))
  · have d := not_le.mp z
    rw [lt_abs] at d
    rcases d with d|d
    · rw [near_flip]
      exact (right (by linarith)).trans (add_le_add (le_refl _)
        (near_far (amt_lo h) o.c1 (by linarith) (by linarith)))
    exact (left (by linarith)).trans (near_far (amt_lo h) o.c1 hk (by linarith))

lemma residual_pos (o : Opt r c) (h : Top c u) (hm : 0 ≤ m) (hmt : m ≤ t)
    (hx : 0 ≤ x) (hxt : x ≤ 2*t)
    (hz : 2*m ≤ x → v ≤ 0)
    (hs : x ≤ 2*m → Safe c (amt c u) m (2*m-x) v) :
    let cost := 4*x*m^3 - 6*m^4 + v - 2*x*(t-m)
    cost ≤ c*x^4 ∧ (t ≤ x → cost ≤ wide c t x) ∧ cost ≤ res (amt c u) t x := by
  intro cost
  have hp := mul_nonneg hx (sub_nonneg.mpr hmt)
  rcases le_total (2*m) x with l|l
  · have e : cost ≤ x^4/8 := by
      have g := free_le hm l
      unfold free at g
      unfold cost
      linarith only [g,hp,hz l]
    refine ⟨e.trans ?_,fun z => e.trans ?_,e.trans ?_⟩
    · linarith only [mul_nonneg (show 0 ≤ c-1/8 by linarith [o.c0]) (show 0 ≤ x^4 by positivity)]
    · exact wide_free.trans (wide_mono o (by linarith) (by linarith) z)
    · exact (res_free (amt_lo h) hx).trans (res_mono (amt_lo h) hx (by linarith) (by linarith))
  have g := hs l
  have e : m ≤ x → cost ≤ wide c m x := by
    intro z
    have b := g.left (by linarith)
    unfold low at b
    unfold cost wide
    linarith only [hp,b]
  refine ⟨?_,fun z => (e (hmt.trans z)).trans (wide_mono o l hmt z),?_⟩
  · rcases le_total m x with z|z
    · apply (e z).trans
      have f := wide_mono o l z le_rfl
      exact f.trans (by unfold wide; apply le_of_eq; ring)
    have b := g.right (by linarith)
    unfold high low at b
    unfold cost
    linarith only [b,hp]
  · apply le_trans _ (res_mono (amt_lo h) hx hm hmt)
    have b := g.close
    rw [near_flip _ _ (2*m-x),show 2*m-(2*m-x)=x by ring] at b
    unfold cost res
    linarith only [b,hp]

end
end NestedCut.Unequal.Sharp
