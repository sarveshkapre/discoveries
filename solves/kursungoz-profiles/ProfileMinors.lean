import Mathlib

/-! Three local arguments for the two-component profiles.
All coefficient arithmetic is over integers. -/
namespace Profiles

def lc (l x r : ℤ) : Prop := 0 ≤ x^2 - l*r

lemma rising (x f g k : ℤ) (hf : 0 ≤ f) (hx : 0 ≤ x)
    (hxk : x ≤ k*f) (hs : (k+1)*(g-f) ≤ f) :
    lc x (x+f) (x+f+g) := by
  unfold lc
  by_cases h : g ≤ f
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr h),sq_nonneg f]
  · have h₁ := mul_le_mul_of_nonneg_right hxk (sub_nonneg.mpr (le_of_not_ge h))
    have h₂ := mul_le_mul_of_nonneg_left hs hf
    nlinarith [mul_nonneg hf (sub_nonneg.mpr (le_of_not_ge h))]

lemma arc (l x r : ℤ) (hl : 0 ≤ l) (hd : r-x ≤ x-l) : lc l x r := by
  unfold lc
  nlinarith [mul_nonneg hl (show 0 ≤ (x-l)-(r-x) by omega),sq_nonneg (x-l)]

def doubleTri (x : ℤ) : ℤ := x*(x+1)

def tail (h x : ℤ) : ℤ := doubleTri x + doubleTri (max 0 (x-h))

theorem tail_strict (h x : ℤ) (hx : 1 ≤ x) :
    0 < tail h x ^ 2 - tail h (x-1) * tail h (x+1) := by
  by_cases he : x < h
  · unfold tail
    rw [max_eq_left (show x-h ≤ 0 by omega),max_eq_left (show x-1-h ≤ 0 by omega),
        max_eq_left (show x+1-h ≤ 0 by omega)]
    unfold doubleTri
    nlinarith [sq_nonneg x]
  · have hm : doubleTri (max 0 (x-1-h)) = doubleTri (x-1-h) := by
      by_cases hz : x = h
      · subst h
        simp [doubleTri,show x-1-x = -1 by omega]
      · rw [max_eq_right (by omega)]
    unfold tail
    rw [hm,max_eq_right (show 0 ≤ x-h by omega),max_eq_right (show 0 ≤ x+1-h by omega)]
    unfold doubleTri
    have e : (x*(x+1) + (x-h)*(x-h+1))^2 -
        ((x-1)*(x-1+1)+(x-1-h)*(x-1-h+1))*((x+1)*(x+1+1)+(x+1-h)*(x+1-h+1)) =
        4*(2*x*(x-h)+x+(x-h)) := by ring
    rw [e]
    have : 0 ≤ x-h := by omega
    have : 0 ≤ 2*x*(x-h) := mul_nonneg (by omega) this
    omega

theorem tail_with_join (h x l c r : ℤ) (hx : 1 ≤ x) (hl : 2*l ≤ tail h (x+1))
    (hc : 2*c = tail h x) (hr : 2*r = tail h (x-1)) (hn : 0 ≤ r) : lc l c r := by
  have ht := tail_strict h x hx
  rw [← hc,← hr] at ht
  unfold lc
  nlinarith [mul_le_mul_of_nonneg_right hl hn]

theorem exceptional : lc 2 4 5 ∧ lc 4 5 5 ∧ lc 5 5 3 ∧ lc 5 3 1 := by unfold lc; decide

#print axioms exceptional

#print axioms rising
#print axioms arc
#print axioms tail_with_join
end Profiles
