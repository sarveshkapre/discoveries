/- Arithmetic ingredient of maxkieff's common-root proof.
See CREDITS.md for sources and the role of Aargau's moment lemma. -/
import BinomialOrder

namespace BinomialOrder

private theorem forced (a b x : ℤ)
    (h : x ^ 2 = 8*a^2 + 5*a*b + 5*b^2) : 5 ∣ a ∧ 5 ∣ x := by
  have hh := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at hh
  have finite : ∀ i j k : ZMod 5,
      k^2 = 8*i^2 + 5*i*j + 5*j^2 → i = 0 ∧ k = 0 := by decide
  have e := finite _ _ _ hh
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e.2⟩

theorem maxkieff_descent (a b x y : ℤ)
    (h : x ^ 2 = 8*a^2 + 5*a*b + 5*b^2)
    (k : y ^ 2 = 8*b^2 + 5*b*a + 5*a^2) : a = 0 ∧ b = 0 := by
  by_cases done : a = 0 ∧ b = 0
  · exact done
  obtain ⟨⟨c,hc⟩,⟨s,hs⟩⟩ := forced a b x h
  obtain ⟨⟨d,hd⟩,⟨t,ht⟩⟩ := forced b a y k
  have h' : s^2 = 8*c^2 + 5*c*d + 5*d^2 := by
    rw [hc,hd,hs] at h
    apply mul_left_cancel₀ (show (25 : ℤ) ≠ 0 by decide)
    linear_combination h
  have k' : t^2 = 8*d^2 + 5*d*c + 5*c^2 := by
    rw [hc,hd,ht] at k
    apply mul_left_cancel₀ (show (25 : ℤ) ≠ 0 by decide)
    linear_combination k
  obtain ⟨e,f⟩ := maxkieff_descent c d s t h' k'
  simp [hc,hd,e,f]
termination_by a.natAbs + b.natAbs
decreasing_by
  rw [hc,hd,Int.natAbs_mul,Int.natAbs_mul]
  norm_num
  omega

/- The first four moments suffice for these two width formulas.
The algebra follows Aargau's normalization in uniform_normalized_excludes. -/
set_option maxHeartbeats 4000000 in
theorem width_pair (p r s t : ℝ) (hp : p ≠ 0) (hq : 1-p ≠ 0)
    (h2 : p*((1-p)^2+r) + (1-p)*((-p)^2+s) = t)
    (h3 : p*((1-p)^3+3*(1-p)*r) + (1-p)*((-p)^3+3*(-p)*s) = 0)
    (h4 : p*((1-p)^4+6*(1-p)^2*r+13*r^2/5) +
        (1-p)*((-p)^4+6*(-p)^2*s+13*s^2/5) = 13*t^2/5) :
    9*r = 8*p^2+5*p*(1-p)+5*(1-p)^2 ∧
    9*s = 8*(1-p)^2+5*(1-p)*p+5*p^2 := by
  have cancel {z : ℝ} (e : p*(1-p)*z=0) : z=0 :=
    (mul_eq_zero.mp e).resolve_left (mul_ne_zero hp hq)
  have er : r=s+(2*p-1)/3 := by
    apply sub_eq_zero.mp
    apply cancel
    linear_combination h3/3
  subst r
  have et : t=s + p*(2*p-1)/3+p*(1-p) := by linear_combination -h2
  subst t
  have es : s=(8*p^2-11*p+8)/9 := by
    apply sub_eq_zero.mp
    apply cancel
    linear_combination (5:ℝ)/4*h4
  rw [es]
  constructor <;> ring

end BinomialOrder
