module

public import ShiftAdvance

@[expose] public section

/-! Mixed terms. The two orders of advancing and creating have different signs. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}

theorem sign_snoc (h : Small a w) : signW (w++[a]) = signW w := by
  induction w with
  | nil => simp [signW,cross]
  | cons b v ih =>
    obtain ⟨e,h⟩ := small_cons.mp h
    simp only [List.cons_append,signW,cross_append,ih h,cross,sgn_smaller e,mul_one]

theorem Alt.pairing (h : Alt f) (m : ℕ) : Alt (pair m f) := by
  intro t i j u
  unfold pair
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  have e := ((h.pre k).pre (mate m k)) t i j u
  simp only [head_apply] at e
  rw [e,mul_neg]

theorem adv_one (h : Good w) (s : Small m w) (q : Weight) :
    adv (2*m+1) (headAt (2*m) (obs q)) w = oddI w.length * q (w.length+1) := by
  rw [adv_high h (s.weaken (show m≤2*m+1 by omega)) q (s.weaken (by omega))
    (fun _ _ => by omega),← mul_assoc]
  have flip : oddI w.length * eps (w.length-1) = oddI w.length := by
    cases w with
    | nil => rfl
    | cons b v =>
      rw [List.length_cons,Nat.add_sub_cancel,odd_next,ep_odd]
      linear_combination 2*odd_sq v.length
  rw [flip]

theorem one_adv (h : Good w) (s : Small m w) (q : Weight) :
    adv (2*m+1) (obs q) (2*m::w) = (1-oddI w.length) * q (w.length+1) := by
  rw [adv,adv_one h s,obs,signW,sign_inc h,List.length_cons,
    cross_below (s.weaken (show m≤2*m+(2*m+1) by omega)),ep_odd]
  ring

theorem adv_pairs (h : Good w) (s : Small m w) (q : Weight) :
    adv (2*m+1) (pair m (obs q)) w =
    oddI w.length * ((eps m+eps w.length)*q (w.length+2)) := by
  refine adv_uniform ((obs_alt q).pairing m) _ _ ?_
  rintro u x t rfl
  obtain ⟨g,sm,len⟩ := drop_letter h s
  have h0 : pair m (obs q) ((u++t)++[x+(2*m+1)]) =
      pair m (obs (fun j => q (j+1))) (u++t) := by
    refine sum_congr rfl (fun i hi => ?_)
    have := mem_range.mp hi
    let a := x+(2*m+1)
    have st : Small a (i::mate m i::(u++t)) :=
      small_cons.mpr ⟨by unfold a; omega,
      small_cons.mpr ⟨Nat.lt_of_lt_of_le (mate_hi this) (by unfold a; omega),
        sm.weaken (by unfold a; omega)⟩⟩
    have e := sign_snoc st
    simp only [List.cons_append,a] at e
    simp only [obs,e,List.length_append,List.length_cons,List.length_nil]
  rw [h0,pair_val g sm, ←len,ep1,sub_eq_add_neg]

theorem advance_pair_list (m d : ℕ) (f : Obs) (w : Word) :
    adv d (pair m f) w =
    ∑ i ∈ range m, (-2 * eps i) * adv d (headAt (mate m i) (headAt i f)) w := by
  have aux (F : ℕ → Obs) (u : Word) :
      adv d (fun t => ∑ i ∈ range m, (-2 * eps i) * F i t) u =
        ∑ i ∈ range m, (-2 * eps i) * adv d (F i) u := by
    induction u generalizing F with
    | nil => simp [adv]
    | cons a t ih =>
      rw [adv]
      have e := ih (fun i => headAt a (F i))
      change _ + adv d (fun w => ∑ i ∈ range m, (-2 * eps i)* headAt a (F i) w) t = _
      rw [e, ← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      rw [adv,mul_add]
  exact aux (fun i => headAt (mate m i) (headAt i f)) w

theorem shifted_pair_eval (h : Good w) (s : Small m w) (q : Weight) (l : i < m) :
    obs q ((i+(2*m+1))::mate m i::w) + obs q (i::(mate m i+(2*m+1))::w) =
    (-1 + signW (i::mate m i::w)) * q (w.length+2) := by
  have h0 := mate_lo l
  have h1 := mate_hi l
  have h2 : m ≤ i+(2*m+1) := by omega
  have h3 : m ≤ mate m i+(2*m+1) := by omega
  simp only [obs,signW,cross,sign_inc h,cross_below (s.weaken h0),
    cross_below (s.weaken h2),cross_below (s.weaken h3),List.length_cons,
    sgn_smaller (show i<mate m i by omega),
    sgn_smaller (show i<mate m i+(2*m+1) by omega),
    sgn_larger (show mate m i<i+(2*m+1) by omega)]
  linear_combination -q (w.length+2)*ep_sq w.length

theorem pairs_adv (h : Good w) (s : Small m w) (q : Weight) :
    pair m (adv (2*m+1) (obs q)) w =
    (1 - eps w.length) * q (w.length+2) + adv (2*m+1) (pair m (obs q)) w := by
  have e : (∑ i ∈ range m, -2 * eps i) = eps m - 1 := by
    simpa [cross] using (sign_sum (w:=[]) (m:=m) good_nil small_nil)
  have sum : (1 - eps w.length) * q (w.length+2) =
      pair m (obs q) w - (∑ i ∈ range m, -2 * eps i) * q (w.length+2) := by
    rw [e,pair_val h s]
    ring
  rw [sum,advance_pair_list]
  unfold pair
  rw [sum_mul,← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  rw [adv,adv,head_apply,← add_assoc,shifted_pair_eval h s q (mem_range.mp hi),obs,
      List.length_cons,List.length_cons]
  ring
end Shift
