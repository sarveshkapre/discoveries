module

public import EvenConstruction
public import SectorUpper

@[expose] public section

namespace ThreeQuarter

open MixedChordalRing

def ValidSteps (m : ℕ) (a b : ℤ) : Prop :=
  1 ≤ a ∧ a < m ∧ 1 ≤ b ∧ b < m ∧ a ≠ b

theorem cover_group_iff (m : ℕ) (a b k : ℤ) :
    Covers m a b k ↔ GroupCover (projection (a : ZMod m) (b : ZMod m)) k := by
  have he (x y : ℤ) :
      projection (a : ZMod m) (b : ZMod m) (x,y) = ((x*a+y*b : ℤ) : ZMod m) := by
    change x • (a:ZMod m) + y • (b:ZMod m) = _
    push_cast
    simp [zsmul_eq_mul]
  constructor
  · intro h z
    obtain ⟨x,y,hb,hz⟩ := h z
    exact ⟨(x,y),hb,(he x y).trans hz⟩
  · intro h z
    obtain ⟨⟨x,y⟩,hb,hz⟩ := h z
    exact ⟨x,y,hb,(he x y).symm.trans hz⟩

/-- No assumption that either step is a unit is needed. -/
theorem cyclic_cover_upper (m : ℕ) (a b k : ℤ) (hm : 0 < m) (hc : Covers m a b k) :
    8*(m:ℤ) ≤ 9*k^2+22*k+9 := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := group_cover_upper _ k ((cover_group_iff m a b k).mp hc)
  simpa using h

theorem cyclic_cover_even_upper (m : ℕ) (a b k : ℤ) (hm : 0 < m) (hk : k%2=0)
    (hc : Covers m a b k) : 8*(m:ℤ) ≤ 9*k^2+22*k+8 := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := group_cover_even_upper _ k hk ((cover_group_iff m a b k).mp hc)
  simpa using h

private theorem cover_second_representative (m : ℕ) (a b k : ℤ) :
    Covers m a ((m:ℤ)+b) k ↔ Covers m a b k := by
  have he (x y : ℤ) :
      ((x*a+y*((m:ℤ)+b):ℤ):ZMod m) = ((x*a+y*b:ℤ):ZMod m) := by
    push_cast
    simp
  simp only [Covers,he]

private theorem exact_second_representative (m : ℕ) (a b k : ℤ) :
    ExactRadius m a ((m:ℤ)+b) k ↔ ExactRadius m a b k := by
  simp only [ExactRadius, cover_second_representative]

theorem exact_maximum_all (k : ℕ) (hk : 0 < k) :
    let m : ℕ := (9*k^2+22*k+9)/8
    let b := (m:ℤ)+familyJump k
    ValidSteps m 1 b ∧ ExactRadius m 1 b k ∧
      ∀ n : ℕ, 0 < n → ∀ a b : ℤ, Covers n a b k → n ≤ m := by
  let m : ℕ := (9*k^2+22*k+9)/8
  let b : ℤ := (m:ℤ)+familyJump k
  have hstep := family_step_range k hk
  have hex := (exact_second_representative (familyOrder k) 1 (familyJump k) k).mpr (family_exact k hk)
  rw [family_order_formula] at hstep hex
  change 2 ≤ b ∧ b < (m:ℤ) at hstep
  change ValidSteps m 1 b ∧ ExactRadius m 1 b k ∧
    ∀ n : ℕ, 0 < n → ∀ a b : ℤ, Covers n a b k → n ≤ m
  refine ⟨⟨by omega,by omega,by omega,hstep.2,by omega⟩, hex, ?_⟩
  change ∀ n : ℕ, 0 < n → ∀ a b : ℤ, Covers n a b k → n ≤ (9*k^2+22*k+9)/8
  intro n hn a b hc
  have h := cyclic_cover_upper n a b (k:ℤ) hn hc
  have hd : (n:ℤ) ≤ (9*(k:ℤ)^2+22*k+9)/8 := by omega
  exact_mod_cast hd

def Conjecture23 : Prop :=
  (∀ s : ℕ, 1 ≤ s →
    let m := 18*s^2+11*s+1
    let b := 18*(s:ℤ)^2+5*s-1
    ValidSteps m 1 b ∧ ExactRadius m 1 b (4*(s:ℤ)) ∧
      ∀ n : ℕ, 0 < n → ∀ a b : ℤ, Covers n a b (4*(s:ℤ)) → n ≤ m) ∧
  (∀ s : ℕ,
    let m := 18*s^2+29*s+11
    let b := 18*(s:ℤ)^2+23*s+7
    ValidSteps m 1 b ∧ ExactRadius m 1 b (4*(s:ℤ)+2) ∧
      ∀ n : ℕ, 0 < n → ∀ a b : ℤ, Covers n a b (4*(s:ℤ)+2) → n ≤ m)

/-- Both explicit families and the sharp upper bounds in Conjecture 2.3
of Dalfó, Fiol, and Reyes, arXiv:2609.33718. -/
theorem conjecture_2_3 : Conjecture23 := by
  constructor
  · intro s hs
    dsimp
    have hs' : (1:ℤ) ≤ s := by exact_mod_cast hs
    have hm : ((18*s^2+11*s+1:ℕ):ℤ)=18*(s:ℤ)^2+11*s+1 := by push_cast; ring
    have hb : 2 ≤ 18*(s:ℤ)^2+5*s-1 := by nlinarith only [hs',sq_nonneg (s:ℤ)]
    have hb' : 18*(s:ℤ)^2+5*s-1 < ((18*s^2+11*s+1:ℕ):ℤ) := by
      nlinarith only [hm,hs']
    refine ⟨⟨by omega, by omega, by omega, hb', by omega⟩, ?_, ?_⟩
    · have hex := (exact_second_representative
        (orderEven s false) 1 (jumpEven s false) (radiusEven s false)).mpr
        (even_family s false (Or.inl hs))
      dsimp [orderEven,jumpEven,radiusEven] at hex
      have he : 18*(s:ℤ)^2+11*s+1+(-(6*(s:ℤ)+2)) = 18*(s:ℤ)^2+5*s-1 := by ring
      simpa only [he, add_zero] using hex
    · intro n hn a b hc
      have h := cyclic_cover_even_upper n a b (4*(s:ℤ)) hn (by omega) hc
      have h' : (n:ℤ) ≤ ((18*s^2+11*s+1:ℕ):ℤ) := by nlinarith only [h,hm]
      exact_mod_cast h'
  · intro s
    dsimp
    have hs' : (0:ℤ) ≤ s := by positivity
    have hm : ((18*s^2+29*s+11:ℕ):ℤ)=18*(s:ℤ)^2+29*s+11 := by push_cast; ring
    have hb : 2 ≤ 18*(s:ℤ)^2+23*s+7 := by nlinarith only [hs',sq_nonneg (s:ℤ)]
    have hb' : 18*(s:ℤ)^2+23*s+7 < ((18*s^2+29*s+11:ℕ):ℤ) := by
      nlinarith only [hm,hs']
    refine ⟨⟨by omega, by omega, by omega, hb', by omega⟩, ?_, ?_⟩
    · have hex := (exact_second_representative
        (orderEven s true) 1 (jumpEven s true) (radiusEven s true)).mpr
        (even_family s true (Or.inr rfl))
      dsimp [orderEven,jumpEven,radiusEven] at hex
      have he : 18*(s:ℤ)^2+29*s+11+(-(6*(s:ℤ)+2+2)) =
          18*(s:ℤ)^2+23*s+7 := by ring
      simpa only [he] using hex
    · intro n hn a b hc
      have h := cyclic_cover_even_upper n a b (4*(s:ℤ)+2) hn (by omega) hc
      have h' : (n:ℤ) ≤ ((18*s^2+29*s+11:ℕ):ℤ) := by nlinarith only [h,hm]
      exact_mod_cast h'

#print axioms conjecture_2_3
#print axioms exact_maximum_all

end ThreeQuarter
