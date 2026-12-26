module

public import Mathlib

@[expose] public section

namespace ThreeQuarter

def InBall (k x y : ℤ) : Prop :=
  |x|+|y| ≤ k ∧ (0 ≤ x ∨ 0 ≤ y)

def Covers (m : ℕ) (a b k : ℤ) : Prop :=
  ∀ z : ZMod m, ∃ x y : ℤ, InBall k x y ∧ ((x*a+y*b : ℤ) : ZMod m) = z

def ExactRadius (m : ℕ) (a b k : ℤ) : Prop :=
  Covers m a b k ∧ ¬ Covers m a b (k-1)

theorem three_forms (m : ℕ) (a b k : ℤ) (z : ZMod m) :
    (∃ x y : ℤ, InBall k x y ∧ ((x*a+y*b : ℤ) : ZMod m) = z) ↔
    ∃ p q : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ p+q ≤ k ∧
      (((p*a+q*b : ℤ) : ZMod m) = z ∨
        ((-p*a+q*b : ℤ) : ZMod m) = z ∨
        ((p*a-q*b : ℤ) : ZMod m) = z) := by
  constructor
  · rintro ⟨x,y,⟨h,hs⟩,hz⟩
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · exact ⟨x,y,hx,hy,by simpa [abs_of_nonneg hx,abs_of_nonneg hy] using h,Or.inl hz⟩
      · refine ⟨x,-y,hx,by omega,?_,Or.inr (Or.inr ?_)⟩
        · simpa [abs_of_nonneg hx,abs_of_nonpos (le_of_not_ge hy)] using h
        · simpa [sub_eq_add_neg,neg_mul] using hz
    · have hy := hs.resolve_left hx
      refine ⟨-x,y,by omega,hy,?_,Or.inr (Or.inl ?_)⟩
      · simpa [abs_of_nonpos (le_of_not_ge hx),abs_of_nonneg hy] using h
      · simpa using hz
  · rintro ⟨p,q,hp,hq,h,hrep⟩
    rcases hrep with hz | hz | hz
    · exact ⟨p,q,⟨by simpa [abs_of_nonneg hp,abs_of_nonneg hq] using h,Or.inl hp⟩,hz⟩
    · exact ⟨-p,q,⟨by simpa [abs_of_nonneg hp,abs_of_nonneg hq] using h,Or.inr hq⟩,hz⟩
    · refine ⟨p,-q,⟨by simpa [abs_of_nonneg hp,abs_of_nonneg hq] using h,Or.inl hp⟩,?_⟩
      simpa [sub_eq_add_neg,neg_mul] using hz

section Construction

variable (m : ℕ) [NeZero m] (k t q s : ℤ)

private theorem fill (hm : (m:ℤ) = t*q-(s+1))
    (ht : 0 < t) (hs : 0 ≤ s)
    (hfront : t = k+2*s+2) (hrows : k = q+s-1) : Covers m 1 (-t) k := by
  intro z
  let Z : ℤ := z.val
  let j := Z/t
  let l := Z%t
  have hZ0 : 0 ≤ Z := by dsimp [Z]; exact_mod_cast Nat.zero_le z.val
  have hZm : Z < (m:ℤ) := by dsimp [Z]; exact_mod_cast ZMod.val_lt z
  have hZ : (Z:ZMod m) = z := by simp [Z]
  have hl0 : 0 ≤ l := Int.emod_nonneg _ ht.ne'
  have hlt : l < t := Int.emod_lt_of_pos _ ht
  have hj0 : 0 ≤ j := Int.ediv_nonneg hZ0 ht.le
  have hjt : j < q := by
    apply (Int.ediv_lt_iff_lt_mul ht).mpr
    nlinarith only [hZm,hm,hs]
  have hsplit : Z = t*j+l := by
    have hh := Int.emod_add_ediv_mul Z t
    change l + j*t = Z at hh
    linarith only [hh,mul_comm t j]
  by_cases h : l ≤ k-j
  · refine ⟨l,-j,⟨?_,Or.inl hl0⟩,?_⟩
    · rw [abs_of_nonneg hl0, abs_neg, abs_of_nonneg hj0]
      omega
    · have he : l*1+(-j)*(-t)=Z := by linear_combination -hsplit
      rw [he,hZ]
  · let x := l+s+1-t
    let y := q-1-j
    have hy : 0 ≤ y := by dsimp [y]; omega
    have hlower : -(s+j) ≤ x := by dsimp [x]; omega
    have hupper : x ≤ s+j := by dsimp [x]; omega
    refine ⟨x,y,⟨?_,Or.inr hy⟩,?_⟩
    · rw [abs_of_nonneg hy]
      have ha : |x| ≤ s+j := abs_le.mpr ⟨hlower,hupper⟩
      dsimp [y]
      omega
    · have he : x*1+y*(-t)=Z-(m:ℤ) := by
        dsimp [x,y]
        linear_combination -hsplit+hm
      rw [he]
      push_cast
      simp [hZ]

private theorem miss (hm : (m:ℤ) = t*q-(s+1))
    (hk : 1 ≤ k) (ht : k < t) (hs : 0 ≤ s) (hQ : s+1 ≤ q)
    (hfront : t = k+2*s+2) (hrows : k = q+s-1)
    (hspan : t*(k-1)+k < 2*(m:ℤ)) : ¬ Covers m 1 (-t) (k-1) := by
  intro cover
  obtain ⟨x,y,⟨hlen,hsector⟩,hres⟩ := cover (k : ZMod m)
  have hEq : ((x-t*y:ℤ):ZMod m)=(k:ZMod m) := by
    simpa [sub_eq_add_neg,mul_comm] using hres
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp hEq.symm
  have hX : |x| ≤ k-1 := by linarith [abs_nonneg y]
  have hY : |y| ≤ k-1 := by linarith [abs_nonneg x]
  have hbound : |x-t*y| ≤ t*(k-1) := by
    calc
      |x-t*y| ≤ |x|+|t*y| := abs_sub _ _
      _ = |x|+t*|y| := by rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ t)]
      _ ≤ t*(|x|+|y|) := by nlinarith only [mul_nonneg (show 0 ≤ t-1 by omega) (abs_nonneg x)]
      _ ≤ t*(k-1) := mul_le_mul_of_nonneg_left hlen (by omega)
  have hPM : (0:ℤ) < (m:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hL : -1 ≤ l ∧ l ≤ 1 := by
    obtain ⟨ha,hb⟩ := abs_le.mp hbound
    constructor
    · by_contra! h
      nlinarith only [ha,hl,hspan,mul_nonneg hPM.le (show 0 ≤ -2-l by omega)]
    · by_contra! h
      nlinarith only [hb,hl,hspan,hk,mul_nonneg hPM.le (show 0 ≤ l-2 by omega)]
  have hX' := abs_le.mp hX
  have hY' := abs_le.mp hY
  have hc : l=-1 ∨ l=0 ∨ l=1 := by omega
  rcases hc with hneg | hzero | hpos
  · rw [hneg] at hl
    have hye : y=q-1 := by
      by_contra! h
      by_cases hh : y ≥ q
      · nlinarith only [hl,hm,hs,hX'.2,mul_nonneg (show 0 ≤ t by omega)
          (show 0 ≤ y-q by omega)]
      · nlinarith only [hl,hm,hs,hX'.1,hfront,mul_nonneg (show 0 ≤ t by omega)
          (show 0 ≤ q-2-y by omega)]
    have hxe : x = -s-1 := by
      rw [hye] at hl
      nlinarith only [hl,hm,hfront]
    rw [hxe,hye,abs_of_nonpos (by omega : -s-1≤0),abs_of_nonneg (by omega : 0≤q-1)] at hlen
    omega
  · rw [hzero,mul_zero] at hl
    rcases hsector with hxs | hys
    · have hne : ¬ y ≤ -1 := by
        intro hh
        nlinarith only [hl,hxs,ht,mul_nonneg (show 0 ≤ t by omega)
          (show 0 ≤ -1-y by omega)]
      nlinarith only [hl,hX'.2,mul_nonneg (show 0 ≤ t by omega)
        (show 0 ≤ y by omega)]
    · nlinarith only [hl,hX'.2,mul_nonneg (show 0 ≤ t by omega) hys]
  · rw [hpos,mul_one] at hl
    have hye : y = -q := by
      by_contra! h
      by_cases hh : y ≥ -q+1
      · nlinarith only [hl,hm,hfront,hX'.2,hs,hk,mul_nonneg (show 0 ≤ t by omega)
          (show 0 ≤ y+q-1 by omega)]
      · have hx : 0 ≤ x := hsector.resolve_right (by omega)
        nlinarith only [hl,hm,hfront,hx,hs,mul_nonneg (show 0 ≤ t by omega)
          (show 0 ≤ -1-y-q by omega)]
    have hx : x = k-(s+1) := by rw [hye] at hl; nlinarith only [hl,hm]
    rw [hx,hye,abs_of_nonneg (by omega : 0≤k-(s+1)),abs_neg,
      abs_of_nonneg (by omega : 0≤q)] at hlen
    omega

end Construction

def orderEven (s : ℕ) (oddHalf : Bool) : ℕ :=
  if oddHalf then 18*s^2+29*s+11 else 18*s^2+11*s+1

def jumpEven (s : ℕ) (oddHalf : Bool) : ℤ :=
  - (6*(s:ℤ)+2+if oddHalf then 2 else 0)

def radiusEven (s : ℕ) (oddHalf : Bool) : ℤ :=
  4*(s:ℤ)+if oddHalf then 2 else 0

/-- The explicit families in Conjecture 2.3 attain the proposed exact
sector radius. Their second generator is given by a negative representative. -/
theorem even_family (s : ℕ) (oddHalf : Bool) (h : 1 ≤ s ∨ oddHalf = true) :
    ExactRadius (orderEven s oddHalf) 1 (jumpEven s oddHalf) (radiusEven s oddHalf) := by
  cases oddHalf
  · have hp : 1 ≤ s := by simpa using h
    let m := 18*s^2+11*s+1
    have : NeZero m := ⟨by dsimp [m]; positivity⟩
    have hm : (m:ℤ) = (6*(s:ℤ)+2)*(3*(s:ℤ)+1)-((s:ℤ)+1) := by
      dsimp [m]; ring
    have hf := fill m (4*(s:ℤ)) (6*(s:ℤ)+2) (3*(s:ℤ)+1) (s:ℤ) hm
      (by omega) (by omega) (by omega) (by omega)
    have hn := miss m (4*(s:ℤ)) (6*(s:ℤ)+2) (3*(s:ℤ)+1) (s:ℤ) hm
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    · exact ⟨hf,hn⟩
    · have hp' : (1:ℤ) ≤ s := by exact_mod_cast hp
      nlinarith only [hm,hp',sq_nonneg (s:ℤ)]
  · let m := 18*s^2+29*s+11
    have : NeZero m := ⟨by dsimp [m]; positivity⟩
    have hm : (m:ℤ) = (6*(s:ℤ)+2+2)*(3*(s:ℤ)+1+2)-((s:ℤ)+1) := by
      dsimp [m]; ring
    have hf := fill m (4*(s:ℤ)+2) (6*(s:ℤ)+2+2) (3*(s:ℤ)+1+2) (s:ℤ) hm
      (by omega) (by omega) (by omega) (by omega)
    have hn := miss m (4*(s:ℤ)+2) (6*(s:ℤ)+2+2) (3*(s:ℤ)+1+2) (s:ℤ) hm
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    · exact ⟨hf,hn⟩
    · have hp' : (0:ℤ) ≤ s := by exact_mod_cast Nat.zero_le s
      nlinarith only [hm,hp',sq_nonneg (s:ℤ)]

theorem even_generators (s : ℕ) (oddHalf : Bool) (h : 1 ≤ s ∨ oddHalf = true) :
    let m := orderEven s oddHalf
    let b : ZMod m := (jumpEven s oddHalf : ℤ)
    (1 : ZMod m) ≠ 0 ∧ b ≠ 0 ∧ b ≠ 1 := by
  let m := orderEven s oddHalf
  let j := jumpEven s oddHalf
  have hm : 1 < (m:ℤ) := by
    cases oddHalf
    · have hs : (1:ℤ) ≤ s := by exact_mod_cast (show 1 ≤ s by simpa using h)
      dsimp [m,orderEven]
      push_cast
      nlinarith only [hs,sq_nonneg (s:ℤ)]
    · dsimp [m,orderEven]
      push_cast
      have hs : (0:ℤ) ≤ s := by exact_mod_cast Nat.zero_le s
      nlinarith only [hs,sq_nonneg (s:ℤ)]
  have hj : 1 < j+(m:ℤ) ∧ j+(m:ℤ) < (m:ℤ) := by
    cases oddHalf
    · have hs : (1:ℤ) ≤ s := by exact_mod_cast (show 1 ≤ s by simpa using h)
      dsimp [j,m,jumpEven,orderEven]
      push_cast
      constructor <;> nlinarith only [hs,sq_nonneg (s:ℤ)]
    · have hs : (0:ℤ) ≤ s := by exact_mod_cast Nat.zero_le s
      dsimp [j,m,jumpEven,orderEven]
      push_cast
      constructor <;> nlinarith only [hs,sq_nonneg (s:ℤ)]
  have hjc : ((j+(m:ℤ):ℤ):ZMod m)=(j:ZMod m) := by
    push_cast
    simp
  change (1:ZMod m) ≠ 0 ∧ (j:ZMod m) ≠ 0 ∧ (j:ZMod m) ≠ 1
  rw [← hjc]
  have test (x y : ℤ) (hx : 0 ≤ x ∧ x < (m:ℤ)) (hy : 0 ≤ y ∧ y < (m:ℤ))
      (hxy : x ≠ y) : (x:ZMod m) ≠ (y:ZMod m) := by
    intro he
    have hEq := (ZMod.intCast_eq_intCast_iff' x y m).mp he
    rw [Int.emod_eq_of_lt hx.1 hx.2,Int.emod_eq_of_lt hy.1 hy.2] at hEq
    exact hxy hEq
  exact ⟨by exact_mod_cast test 1 0 ⟨by omega,hm⟩ (by omega) (by omega),
    by exact_mod_cast test (j+m) 0 (by omega) (by omega) (by omega),
    by exact_mod_cast test (j+m) 1 (by omega) (by omega) (by omega)⟩

#print axioms even_family
#print axioms even_generators
#print axioms three_forms

/-- The size of the same two-row family at any natural radius. -/
def familyOrder (k : ℕ) : ℕ :=
  (k + 2*(k/4) + 2) * (k - k/4 + 1) - (k/4 + 1)

def familyJump (k : ℕ) : ℤ := -((k : ℤ) + 2*(k/4 : ℕ) + 2)

theorem family_order_cast (k : ℕ) :
    (familyOrder k : ℤ) = ((k:ℤ)+2*(k/4:ℕ)+2)*((k:ℤ)-(k/4:ℕ)+1) - ((k/4:ℕ)+1) := by
  have hsmall : k/4 ≤ k := by omega
  have hfront : k/4+1 ≤ k+2*(k/4)+2 := by omega
  have hmul := Nat.le_mul_of_pos_right (k+2*(k/4)+2) (show 0 < k-k/4+1 by omega)
  unfold familyOrder
  rw [Nat.cast_sub (hfront.trans hmul)]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hsmall]
  norm_num

theorem family_order_scaled (k : ℕ) :
    9*(k:ℤ)^2+22*k+9 = 8*(familyOrder k:ℤ)+((k:ℤ)-4*(k/4:ℕ)-1)^2 := by
  rw [family_order_cast]
  ring

theorem family_order_formula (k : ℕ) : familyOrder k = (9*k^2+22*k+9)/8 := by
  have hr : 0 ≤ (k:ℤ)-4*(k/4:ℕ) ∧ (k:ℤ)-4*(k/4:ℕ) < 4 := by omega
  have he : 0 ≤ ((k:ℤ)-4*(k/4:ℕ)-1)^2 ∧ ((k:ℤ)-4*(k/4:ℕ)-1)^2 < 8 := by
    refine ⟨sq_nonneg _, ?_⟩
    nlinarith only [mul_nonneg (show 0 ≤ (k:ℤ)-4*(k/4:ℕ)+1 by omega)
      (show 0 ≤ 3-((k:ℤ)-4*(k/4:ℕ)) by omega)]
  have hd := family_order_scaled k
  have hn : (familyOrder k:ℤ) = (9*(k:ℤ)^2+22*k+9)/8 := by omega
  exact_mod_cast hn

theorem family_exact (k : ℕ) (hk : 0 < k) :
    ExactRadius (familyOrder k) 1 (familyJump k) k := by
  let s : ℤ := (k / 4 : ℕ)
  let t : ℤ := (k:ℤ)+2*s+2
  let q : ℤ := (k:ℤ)-s+1
  let m := familyOrder k
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs4 : 4*s ≤ (k:ℤ) := by dsimp [s]; omega
  have hk' : 1 ≤ (k:ℤ) := by exact_mod_cast hk
  have ht : 0 < t := by dsimp [t]; omega
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hm : (m:ℤ)=t*q-(s+1) := family_order_cast k
  have hpos : 0 < (m:ℤ) := by
    have hp := mul_le_mul_of_nonneg_left (show (1:ℤ)≤q by omega) ht.le
    dsimp [t] at hp
    nlinarith only [hm,hp,hk',hs]
  have : NeZero m := ⟨by exact_mod_cast hpos.ne'⟩
  have ht' : t = k + 2*s+2 := rfl
  have hq' : (k:ℤ)=q+s-1 := by dsimp [q]; omega
  have hspan : t*((k:ℤ)-1)+k < 2*(m:ℤ) := by
    have he : 2*(m:ℤ)-(t*((k:ℤ)-1)+k) = t*((k:ℤ)-2*s+2) := by
      rw [hm]
      dsimp [t,q]
      ring
    have hp := mul_pos ht (show 0 < (k:ℤ)-2*s+2 by omega)
    linarith only [he,hp]
  have hcov := fill m (k:ℤ) t q s hm ht hs ht' hq'
  have hmiss := miss m (k:ℤ) t q s hm hk' (by dsimp [t]; omega) hs
    (by dsimp [q]; omega) ht' hq' hspan
  exact ⟨hcov,hmiss⟩

theorem family_step_range (k : ℕ) (hk : 0 < k) :
    2 ≤ (familyOrder k : ℤ)+familyJump k ∧
      (familyOrder k : ℤ)+familyJump k < familyOrder k := by
  let s : ℤ := (k/4 : ℕ)
  let t : ℤ := (k:ℤ)+2*s+2
  let q : ℤ := (k:ℤ)-s+1
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs4 : 4*s ≤ (k:ℤ) := by dsimp [s]; omega
  have hk' : 1 ≤ (k:ℤ) := by exact_mod_cast hk
  have ht : 0 < t := by dsimp [t]; omega
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hm : (familyOrder k : ℤ) = t*q-(s+1) := family_order_cast k
  change 2 ≤ (familyOrder k:ℤ)-t ∧ (familyOrder k:ℤ)-t < familyOrder k
  constructor
  · have hp := mul_le_mul_of_nonneg_left hq ht.le
    change t*2 ≤ t*q at hp
    have ht' : t = k+2*s+2 := rfl
    nlinarith only [hm,hp,ht',hs,hk']
  · omega

#print axioms family_exact
#print axioms family_order_formula

end ThreeQuarter
