import Horizontal
namespace InitialPermutable.Swap
open scoped Classical
variable {h k : ℕ}

def clearFirst (g : Diagram h k) : Prop := ∀ r, g.val r (2^r) = 0

def down (g : Diagram (h+1) 1) : Diagram h 2 := by
  refine ⟨fun r j => g.val (r+1) j,?_,?_⟩
  · intro r j hn
    obtain ⟨hr,hj⟩ := g.property.1 (r+1) j hn
    exact ⟨by omega, by simpa only [mul_one,pow_succ] using hj⟩
  · intro r t j hn
    change g.val (r+t+1+1) _ ≠ 0 at hn
    rw [show r+t+1+1 = r+1+t+1 by omega] at hn
    exact g.property.2 (r+1) t j hn

theorem down_ok (g : Diagram (h+1) 1) :
    g.val 0 0 = g.val 0 1 → clearFirst (down g) := by
  intro he r
  by_contra hn
  have hh : g.val (0+r+1) (2^r*(2*0+1)) ≠ 0 := by
    simpa only [zero_add,mul_zero,zero_add,mul_one] using (show g.val (r+1) (2^r) ≠ 0 from hn)
  exact g.property.2 0 r 0 hh he

def stack (b q : Bit) (g : Diagram h 2) (he : b = q → clearFirst g) :
    Diagram (h+1) 1 := by
  let v : Grid := fun r j => match r with
    | 0 => if j = 0 then b else if j = 1 then q else 0
    | i+1 => g.val i j
  refine ⟨v, ?_, ?_⟩
  · rintro (_|i) j hn
    · have hj : j ≤ 1 := by
        by_contra! hj
        exact hn (by simp [v,show j ≠ 0 by omega,show j ≠ 1 by omega])
      exact ⟨by omega,by simpa using hj⟩
    · obtain ⟨hr,hj⟩ := g.property.1 i j hn
      exact ⟨by omega,by simpa only [mul_one,pow_succ] using hj⟩
  · rintro (_|i) t j hn
    · change g.val (0+t) (2^t*(2*j+1)) ≠ 0 at hn
      rw [zero_add] at hn
      have hh := (g.property.1 _ _ hn).2
      have := Nat.le_of_mul_le_mul_left hh (by positivity)
      have hj : j = 0 := by omega
      subst j
      simp only [mul_zero,zero_add,mul_one] at hn
      exact fun heq => hn (he heq t)
    · change g.val (i.succ+t) _ ≠ 0 at hn
      rw [show i.succ+t=i+t+1 by omega] at hn
      exact g.property.2 i t j hn

theorem down_inj : Function.Injective
    (fun g : Diagram (h+1) 1 => (g.val 0 0,g.val 0 1,down g)) := by
  intro a b he
  obtain ⟨he₀,he⟩ := Prod.mk.inj he
  obtain ⟨he₁,hd⟩ := Prod.mk.inj he
  apply grid_ext
  rintro (_|i) j _ hj
  · simp only [pow_zero,mul_one] at hj
    interval_cases j <;> assumption
  · exact congrArg (fun v : Diagram h 2 => v.val i j) hd

theorem vertical_sum (F : Bit → Bit → Diagram h 2 → ℕ) :
    (∑ g : Diagram (h+1) 1, F (g.val 0 0) (g.val 0 1) (down g)) =
    ∑ b, ∑ q, ∑ w, if b = q → clearFirst w then F b q w else 0 := by
  let f (p : Bit × Bit × Diagram h 2) :=
    if p.1 = p.2.1 → clearFirst p.2.2 then F p.1 p.2.1 p.2.2 else 0
  have hs : ∑ x, f x = ∑ b, ∑ q, ∑ w, if b = q → clearFirst w then F b q w else 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  refine Eq.trans ?_ hs
  apply Fintype.sum_of_injective _ down_inj
  · rintro ⟨b,q,w⟩ hn
    exact if_neg fun he => hn ⟨stack b q w he,rfl⟩
  · intro g
    exact (if_pos (down_ok g)).symm

theorem below_left (g : Diagram (h+1) 1) : left g = (g.val 0 0,left (down g)) := rfl

theorem below_right (g : Diagram (h+1) 1) : right g = (g.val 0 1,right (down g)) := by
  unfold right
  rw [pack]
  congr 1
  · apply (packed h).mpr
    intro i _
    change g.val (i+1) _ = g.val (i+1) _
    rw [pow_succ,mul_one]

theorem below_clear (g : Diagram (h+1) 1) :
    clearFirst g ↔ g.val 0 1 = 0 ∧ clearFirst (sliceD 1 1 (down g)) := by
  have aux (r : ℕ) : (sliceD 1 1 (down g)).val r (2^r) = g.val (r+1) (2^(r+1)) := by
    by_cases hr : r < h
    · rw [slice_at 1 1 _ _ _ hr (by simp),mul_one,← two_mul, mul_comm,← pow_succ]
      rfl
    rw [beyond _ _ _ (by omega), beyond g _ _ (by omega)]
  constructor
  · intro hh
    exact ⟨by simpa using hh 0,fun r => (aux r).trans (hh _)⟩
  · rintro ⟨ha,hb⟩ (_|i)
    · simpa using ha
    · exact (aux i).symm.trans (hb i)

theorem same_clear (g : Diagram h 2) :
    clearFirst g ↔ clearFirst (sliceD 0 1 g) := by
  have aux (r : ℕ) : (sliceD 0 1 g).val r (2^r) = g.val r (2^r) := by
    by_cases hr : r < h
    · rw [slice_at _ _ _ _ _ hr (by simp),mul_zero,zero_add]
    rw [beyond _ _ _ (by omega),beyond g _ _ (by omega)]
  exact ⟨fun h r => (aux r).trans (h r),fun h r => (aux r).symm.trans (h r)⟩
end InitialPermutable.Swap
