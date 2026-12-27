module

public import ShiftSign

@[expose] public section

/-! The pair-creation part of the long step. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}

theorem mate_lo (h : i < m) : m ≤ mate m i := by unfold mate; omega
theorem mate_hi (h : i < m) : mate m i < 2*m := by unfold mate; omega

def coeff (i : ℕ) (w : Word) : ℤ := (-2 * eps i) * cross i w * eps w.length

theorem coeff_sum (h : Good w) (s : Small m w) :
    (∑ i ∈ range m, coeff i w) = eps m - eps w.length := by
  unfold coeff
  rw [← sum_mul,sign_sum h s,sub_mul, mul_assoc, ep_sq]
  ring

theorem coeff_diag (h : Good w) (s : Small m w) :
    (∑ i ∈ range m, coeff i w * coeff i w) = 4 * ((m:ℤ)-w.length) := by
  rw [← cross_diag h s, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  unfold coeff
  rw [mul_mul_mul_comm _ (eps w.length),ep_sq, mul_one,
    mul_mul_mul_comm _ (cross i w),mul_mul_mul_comm _ (eps i),ep_sq]
  ring

theorem pair_sign (h : Good w) (s : Small m w) (l : i < m) :
    (-2 * eps i) * signW (i::mate m i::w) = coeff i w := by
  have lo := mate_lo l
  rw [signW,cross,sgn_smaller (Nat.lt_of_lt_of_le l lo),
      signW, cross_below (s.weaken lo),sign_inc h]
  unfold coeff
  ring

theorem pair_val (h : Good w) (s : Small m w) (q : Weight) :
    pair m (obs q) w = (eps m-eps w.length) * q (w.length+2) := by
  rw [← coeff_sum h s,sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  simp only [obs,List.length_cons,← mul_assoc,pair_sign h s (mem_range.mp hi)]

theorem nested_cross (i j : ℕ) (a : i<m) (b : j<m) (w : Word) :
    cross i (j::mate m j::w) * cross (mate m i) (j::mate m j::w) =
      if i=j then 0 else cross i w * cross (mate m i) w := by
  have x := mate_lo a
  have y := mate_lo b
  simp only [cross, sgn_smaller (Nat.lt_of_lt_of_le a y),
    sgn_larger (Nat.lt_of_lt_of_le b x)]
  rcases lt_trichotomy i j with e|e|e
  · rw [if_neg e.ne,sgn_smaller e,sgn_larger (by unfold mate; omega)]
    ring
  · subst i; simp
  · rw [if_neg e.ne',sgn_larger e,sgn_smaller (by unfold mate; omega)]
    ring

theorem twice_sign (h : Good w) (s : Small m w) (i j : ℕ) (a : i<m) (b : j<m) :
    (-2 * eps j) * ((-2 * eps i) * signW (i::mate m i::j::mate m j::w)) =
    coeff j w * coeff i w - if i=j then coeff j w * coeff j w else 0 := by
  let t := j::mate m j::w
  have ui : signW (i :: mate m i :: t) =
      (cross i t * cross (mate m i) t) * signW t := by
    rw [signW,cross,sgn_smaller (Nat.lt_of_lt_of_le a (mate_lo a)),signW]
    ring
  dsimp [t] at ui
  rw [ui,nested_cross i j a b]
  split
  · subst i; ring
  · have ee : cross i w * cross (mate m i) w = cross i w * eps w.length :=
      by rw [cross_below (s.weaken (mate_lo a))]
    rw [ee, ← pair_sign h s b]
    dsimp only [coeff]
    ring

theorem pair_pair (h : Good w) (s : Small m w) (q : Weight) :
    pair m (pair m (obs q)) w =
      ((eps m-eps w.length)^2 - 4*((m:ℤ)-w.length)) * q (w.length+4) := by
  rw [← coeff_sum h s, sq,← coeff_diag h s, sum_mul, ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl (fun j hj => ?_)
  rw [pair,mul_sum, mul_sum]
  have hh : coeff j w * coeff j w =
      ∑ i ∈ range m, if i=j then coeff j w * coeff j w else 0 :=
    by simp [hj]
  rw [hh,← sum_sub_distrib,sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← twice_sign h s i j (mem_range.mp hi) (mem_range.mp hj)]
  simp only [obs,List.length_cons, mul_assoc]

theorem pair_one (h : Good w) (s : Small m w) (q : Weight) :
    pair m (obs q) (2*m::w) = (eps m-eps w.length) * eps w.length * q (w.length+3) := by
  rw [← coeff_sum h s,sum_mul,sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  have a := mem_range.mp hi
  have h0 := mate_lo a
  have h1 := mate_hi a
  rw [← pair_sign h s a]
  have e : signW (i::mate m i::2*m::w)=signW (i::mate m i::w)*eps w.length := by
    simp only [signW,cross,sgn_smaller (show i<2*m by omega), sgn_smaller h1,
      cross_below (s.weaken (show m ≤ 2*m by omega))]
    ring
  rw [obs,e]
  simp only [List.length_cons,mul_assoc]

theorem pair_prefix (m : ℕ) (h : Alt f) (a : ℕ) (w : Word) :
    pair m (headAt a f) w = pair m f (a::w) := by
  refine sum_congr rfl (fun i hi => ?_)
  have e := (h.pre i).swap a (mate m i) w
  simp only [head_apply] at e
  rw [head_apply, h.swap a i, e, neg_neg]

end Shift
