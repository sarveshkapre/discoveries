module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145Normal.lean

public import A130145Arrays
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

namespace A130145

/-- Stufken–Tang's five scaled J-characteristics and the baseline count k. -/
structure SignedTuple where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  k : ℕ

/-- Equation (18), the oddness and range requirements, and the alternative orders
(19) and (20), specialized to d = 2 and λ = 2(n+1)+1. -/
def SignedTuple.valid (t : SignedTuple) (n : ℕ) : Prop :=
  t.a % 2 = 1 ∧ t.b % 2 = 1 ∧ t.c % 2 = 1 ∧ t.d % 2 = 1 ∧ t.e % 2 = 1 ∧
  t.a.natAbs ≤ 2*n+1 ∧ t.b.natAbs ≤ 2*n+1 ∧ t.c.natAbs ≤ 2*n+1 ∧
  t.d.natAbs ≤ 2*n+1 ∧ t.e.natAbs ≤ 2*n+1 ∧
  ((2 : ℤ)*n+3) + t.a+t.b+t.c+t.d+t.e = 4*t.k ∧
  t.a ≤ t.b ∧ t.b ≤ t.c ∧
  ((t.c ≤ t.d ∧ t.d ≤ -(t.e.natAbs : ℤ)) ∨
    (t.c ≤ -(t.d.natAbs : ℤ) ∧ t.e ≤ -(t.d.natAbs : ℤ)-2))

def oddMag (m : ℕ) : ℤ := 2*(m : ℤ)+1

def signedMag (m : ℕ) (positive : Bool) : ℤ :=
  if positive then oddMag m else -oddMag m

theorem signedMag_abs (m : ℕ) (sign : Bool) :
    (signedMag m sign).natAbs = 2*m+1 := by
  cases sign <;> unfold signedMag oddMag <;> simp <;> omega

theorem signedMag_odd (m : ℕ) (sign : Bool) : (signedMag m sign) % 2 = 1 := by
  cases sign <;> simp [signedMag, oddMag]

theorem signedMag_positive (m : ℕ) (sign : Bool) :
    decide (0 < signedMag m sign) = sign := by
  cases sign
  · exact decide_eq_false (by change ¬ 0 < -(2*(m : ℤ)+1); omega)
  · exact decide_eq_true (by change 0 < 2*(m : ℤ)+1; omega)

theorem negativeMag_abs (m : ℕ) : (-oddMag m).natAbs = 2*m+1 :=
  signedMag_abs m false

theorem halfOdd (m : ℕ) : (2*m+1)/2 = m := by omega

theorem odd_natAbs_odd (u : ℤ) (h : u % 2 = 1) : u.natAbs % 2 = 1 := by
  omega

theorem restoreOdd (u : ℤ) (h : u % 2 = 1) :
    signedMag (u.natAbs / 2) (decide (0 < u)) = u := by
  have hn := odd_natAbs_odd u h
  by_cases hp : 0 < u
  · simp only [signedMag, hp, decide_true, ite_true, oddMag]
    omega
  · simp only [signedMag, hp, decide_false, Bool.false_eq_true, ite_false, oddMag]
    omega

theorem restoreNegative (u : ℤ) (h : u % 2 = 1) (hn : u ≤ 0) :
    -oddMag (u.natAbs / 2) = u := by
  simpa [signedMag, hn.not_gt] using restoreOdd u h

/-- Only the minimum magnitude can receive the optional positive sign. The
fifth coordinate retains its original position. -/
def encodeNormal (o : MarkedMagnitudes) : SignedTuple :=
  if o.e ≤ o.d then
    ⟨-oddMag o.a, -oddMag o.b, -oddMag o.c, -oddMag o.d,
      signedMag o.e o.positive, o.padding⟩
  else
    ⟨-oddMag o.a, -oddMag o.b, -oddMag o.c, signedMag o.d o.positive,
      -oddMag o.e, o.padding⟩

/-- The sign is read from the minimum coordinate prescribed by (19) or (20). -/
def decodeNormal (t : SignedTuple) : MarkedMagnitudes :=
  ⟨t.a.natAbs/2, t.b.natAbs/2, t.c.natAbs/2, t.d.natAbs/2, t.e.natAbs/2, t.k,
    if t.e.natAbs ≤ t.d.natAbs then decide (0 < t.e) else decide (0 < t.d)⟩

theorem normalWeightBound (o : MarkedMagnitudes) (n : ℕ)
    (ho : o.ordered) (hw : o.weight = n) :
    o.a ≤ n ∧ o.b ≤ n ∧ o.c ≤ n ∧ o.d ≤ n ∧ o.e ≤ n := by
  obtain ⟨a,b,c,d,e,k,sign⟩ := o
  cases sign <;> simp [MarkedMagnitudes.weight, MarkedMagnitudes.ordered] at ho hw ⊢ <;> omega

theorem encodeValid (o : MarkedMagnitudes) (n : ℕ)
    (ho : o.ordered) (hw : o.weight = n) : (encodeNormal o).valid n := by
  have bounds := normalWeightBound o n ho hw
  obtain ⟨a,b,c,d,e,k,sign⟩ := o
  cases sign <;> by_cases h : e ≤ d <;>
    simp [MarkedMagnitudes.ordered, MarkedMagnitudes.weight, Nat.min_eq_left, Nat.min_eq_right,
      encodeNormal, SignedTuple.valid, signedMag, oddMag, h, -Nat.cast_natAbs] at ho hw bounds ⊢ <;> omega

theorem decodeEncode (o : MarkedMagnitudes) : decodeNormal (encodeNormal o) = o := by
  obtain ⟨a,b,c,d,e,k,sign⟩ := o
  have order_iff : 2*e+1 ≤ 2*d+1 ↔ e ≤ d := by omega
  by_cases h : e ≤ d <;> simp only [encodeNormal, decodeNormal, negativeMag_abs,
    signedMag_abs, halfOdd, signedMag_positive, order_iff, h, ite_true, ite_false]

theorem encodeDecode (t : SignedTuple) (n : ℕ) (ht : t.valid n) :
    encodeNormal (decodeNormal t) = t := by
  obtain ⟨a,b,c,d,e,k⟩ := t
  rcases ht with ⟨pa,pb,pc,pd,pe,_,_,_,_,_,_,hab,hbc,hor⟩
  simp only at pa pb pc pd pe hab hbc hor
  rcases hor with ⟨hcd,hde⟩ | ⟨hcd,hed⟩
  · have hmin : e.natAbs ≤ d.natAbs := by omega
    have hbranch : e.natAbs/2 ≤ d.natAbs/2 := by omega
    simp [decodeNormal, encodeNormal, hmin, hbranch,
      restoreNegative a pa (by omega), restoreNegative b pb (by omega),
      restoreNegative c pc (by omega), restoreNegative d pd (by omega), restoreOdd e pe]
  · have pp := odd_natAbs_odd d pd
    have pq := odd_natAbs_odd e pe
    have hmin : ¬e.natAbs ≤ d.natAbs := by omega
    have hbranch : ¬e.natAbs/2 ≤ d.natAbs/2 := by omega
    simp [decodeNormal, encodeNormal, hmin, hbranch,
      restoreNegative a pa (by omega), restoreNegative b pb (by omega),
      restoreNegative c pc (by omega), restoreNegative e pe (by omega), restoreOdd d pd]

theorem decodeValid (t : SignedTuple) (n : ℕ) (ht : t.valid n) :
    (decodeNormal t).ordered ∧ (decodeNormal t).weight = n := by
  obtain ⟨a,b,c,d,e,k⟩ := t
  rcases ht with ⟨pa,pb,pc,pd,pe,_,_,_,_,_,heq,hab,hbc,hor⟩
  simp only at pa pb pc pd pe heq hab hbc hor
  have pA := odd_natAbs_odd a pa
  have pB := odd_natAbs_odd b pb
  have pC := odd_natAbs_odd c pc
  have pD := odd_natAbs_odd d pd
  have pE := odd_natAbs_odd e pe
  rcases hor with ⟨hcd,hde⟩ | ⟨hcd,hed⟩
  · have hmin : e.natAbs ≤ d.natAbs := by omega
    have hbranch : e.natAbs/2 ≤ d.natAbs/2 := by omega
    by_cases hs : 0 < e <;>
      simp [decodeNormal, MarkedMagnitudes.ordered, MarkedMagnitudes.weight,
        hmin, Nat.min_eq_right hbranch, hs, -Nat.cast_natAbs] <;> omega
  · have hmin : ¬e.natAbs ≤ d.natAbs := by omega
    have hbranch : d.natAbs/2 ≤ e.natAbs/2 := by omega
    by_cases hs : 0 < d <;>
      simp [decodeNormal, MarkedMagnitudes.ordered, MarkedMagnitudes.weight,
        hmin, Nat.min_eq_left hbranch, hs, -Nat.cast_natAbs] <;> omega

def normalEquiv (n : ℕ) :
    {t : SignedTuple // t.valid n} ≃ {o : MarkedMagnitudes // o.ordered ∧ o.weight = n} where
  toFun t := ⟨decodeNormal t, decodeValid t n t.property⟩
  invFun o := ⟨encodeNormal o, encodeValid o n o.property.1 o.property.2⟩
  left_inv t := Subtype.ext (encodeDecode t n t.property)
  right_inv o := Subtype.ext (decodeEncode o)

open scoped BigOperators in
theorem arrays_count_from_stufken_tang (n : ℕ)
    (classification : ArrayClass (n + 1) ≃ {t : SignedTuple // t.valid n}) :
    Nat.card (ArrayClass (n + 1)) =
      ∑ j : Fin (n + 1), Nat.card {p : ColoredParts // p.weight = j.val} :=
  arrays_count_from_classification n (classification.trans (normalEquiv n))

#print axioms normalEquiv
#print axioms arrays_count_from_stufken_tang

end A130145
