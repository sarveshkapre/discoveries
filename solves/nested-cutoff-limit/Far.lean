import Quartic

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

variable {r c n k t x m v : ℝ}

def wide (c m x : ℝ) := 2*(x-m)*m^3+c*(2*m-x)^4
def free (m x : ℝ) := 4*x*m^3-6*m^4

lemma free_le (hm : 0 ≤ m) (hx : 2*m ≤ x) : free m x ≤ x^4/8 := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le hx
  apply sub_nonneg.mp
  unfold free
  ring_nf
  positivity

lemma wide_mono (o : Opt r c) (hx : x ≤ 2*m) (hm : m ≤ t) (ht : t ≤ x) :
    wide c m x ≤ wide c t x := by
  have g : 0 ≤ (c-1/4)*((2*t-x)^4-(2*m-x)^4) :=
    mul_nonneg (by linarith [o.c0]) (sub_nonneg.mpr
      (pow_le_pow_left₀ (by linarith) (by linarith) 4))
  have w : ∀ a b d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ d →
      wide (1/4) (a+2*b+d) (2*(a+b+d)) ≤ wide (1/4) (a+2*b+2*d) (2*(a+b+d)) := by
    intro a b d ha hb hd
    apply sub_nonneg.mp
    unfold wide
    ring_nf
    positivity
  have h := w (x-t) (m-x/2) (t-m) (by linarith) (by linarith) (by linarith)
  unfold wide at *
  linarith only [h,g]

lemma wide_free : x^4/8 ≤ wide c (x/2) x := by
  unfold wide
  apply le_of_eq; ring

lemma neg_low (o : Opt r c) (ht : 0 ≤ t) (hx : t ≤ k) (hkn : k ≤ n) :
    base n k t - 2*(2*t-k)*t^3 ≤ low c n k := by
  rcases (show 0 ≤ k by linarith).eq_or_lt with e|e
  · have et : t = 0 := by linarith
    simp [←e,et,base,low]
  have a : 0 ≤ k*(n-t)+t*(k-t) := by
    have j : 0 ≤ n-t := by linarith
    have l : 0 ≤ k-t := by linarith
    positivity
  have h : 0 ≤ c-1/4 := by linarith [o.c0]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < k^2 by positivity)
  rw [show k^2*(low c n k-(base n k t - 2*(2*t-k)*t^3)) =
    2*((k*(n-t)-2*t*(k-t))^2*(k*(n-t)+t*(k-t))+t^2*(k-t)^2*(2*t-k)^2)
      + k^2*((k^2-4*t^2)^2/4+(c-1/4)*k^4) by unfold low base; ring]
  positivity

lemma neg_high (o : Opt r c) (ht0 : 0 ≤ t) (ht : t ≤ n) (_hx : 2*t ≤ k) (hkn : n ≤ k) (h : k ≤ 2*n) :
    base n k t - 2*(2*t-k)*t^3 ≤ high c n k := by
  have g : base n (2*n-k) (n-t) - 2*(2*(n-t)-(2*n-k))*(n-t)^3 ≤ low c n (2*n-k) := by
    rcases le_total (n-t) (2*n-k) with he|he
    · exact neg_low o (by linarith) he (by linarith)
    have aux : ∀ a b d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ d →
        base (a+b+d) a (a+b) - 2*(2*(a+b)-a)*(a+b)^3 ≤ low c (a+b+d) a := by
      intro a b d ha hb hd
      have hc : 0 ≤ c := by linarith [o.c0]
      apply sub_nonneg.mp
      unfold base low
      ring_nf
      positivity
    have y := aux (2*n-k) (k-n-t) t (by linarith) (by linarith) (by
      linarith)
    convert y using 1 <;> ring_nf
  unfold high low base at *
  linarith only [g]


lemma pos_high (o : Opt r c) (ht : t ≤ n) (hx : k ≤ 2*t) (hkn : n ≤ k) :
    base n k t + c*(2*t-k)^4 ≤ high c n k := by
  let a := n-t
  let z := n+t-k
  have ha : 0 ≤ a := by unfold a; linarith
  have hz : 0 ≤ z := by unfold z; linarith
  have he : 0 ≤ t-z := by unfold z; linarith
  have ht0 : 0 ≤ t := by linarith
  have hc : 0 ≤ c-285/1000 := by linarith [o.c0]
  apply sub_nonneg.mp
  rw [show high c n k-(base n k t+c*(2*t-k)^4) =
      2*a*((t-z)^2*(2*t+z) + 14/100*(z-3*a/2)^2*(z+3*a) +
      55/1000*a^3 + 85/1000*a^2*z + 4*(c-285/1000)*z*(a^2+z^2))
      by unfold high low base a z; ring]
  positivity

lemma pos_low (ht : t ≤ n) (hx : k ≤ t) (hk : 0 ≤ k) :
    base n k t + wide c t (2*t-k) ≤ low c n k := by
  apply sub_nonneg.mp
  have e := sub_nonneg.mpr ht
  have a := sub_nonneg.mpr hx
  have p := hk.trans hx
  rw [show low c n k - (base n k t + wide c t (2*t-k)) =
      2*(k*(n-t)^3+3*(t-k)*t*(n-t)^2) by unfold low base wide; ring]
  positivity

end
end NestedCut.Unequal.Sharp
