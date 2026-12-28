import FiveClassification

/-! Finite growth of arbitrary polynomial order really occurs, with eventual periodicity. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

open SignedGreedy.Ternary

/-- Every prescribed binary word followed by a stop is realized,
with a parameter above any requested lower bound. -/
theorem realize (b : ℕ → ℤ) (hb : ∀ i, b i=0 ∨ b i=1) (n : ℕ) (N : ℤ) :
    ∃ q : ℤ, 4 ≤ q ∧ N ≤ q ∧ Stops q n ∧ ∀ i < n, digit q i = b i := by
  let p : ℕ → ℤ := fun i => if i=n then 2 else b i
  have hp (i : ℕ) : 0 ≤ p i ∧ p i < 3 := by
    have := hb i
    dsimp [p];split <;> omega
  obtain ⟨r,hr⟩ := word_class p hp (n+1)
  let z : ℤ := 4+N.natAbs+r.natAbs
  let q := r+3^(n+1)*z
  have hm : 0 < (3:ℤ)^(n+1) := by positivity
  have lo : z ≤ 3^(n+1)*z :=
    le_mul_of_one_le_left (by dsimp [z];omega) (by omega)
  have hw := (hr q).mpr ⟨z,rfl⟩
  have hx (i : ℕ) (hi : i < n) : digit q i=b i := by
    rw [hw i (by omega)]
    simp [p,hi.ne]
  refine ⟨q,?_,?_,⟨?_,?_⟩,hx⟩
  · dsimp only [q,z] at *
    omega
  · dsimp only [q,z] at *
    omega
  · intro i hi
    rw [hx i hi]
    have := hb i
    omega
  · rw [hw n (by omega)];simp [p]

theorem count_ge (q : ℤ) (hq : 4 ≤ q) (i : ℕ) : value q i ≤ count q i := by
  induction i with
  | zero => rw [value,count];nlinarith
  | succ i ih =>
    rw [count]
    have := large q hq i
    have := large q hq (i+1)
    have := digit_bounds q i
    nlinarith

theorem height_growth (q : ℤ) (hq : 4 ≤ q) (d : ℕ) :
    (9*q+8)^d < value q (2*d) := by
  induction d with
  | zero => have := large q hq 0;norm_num;omega
  | succ d ih =>
    rw [pow_succ,show 2*(d+1)=2*d+1+1 by omega]
    have twice (i : ℕ) : 2*q*value q i < value q (i+1) := by
      have := large q hq i
      nlinarith [expand q hq i]
    have H : 9*q+8 ≤ 2*q*(2*q) := by nlinarith
    calc
      _ < value q (2*d)*(9*q+8) := mul_lt_mul_of_pos_right ih (by omega)
      _ ≤ value q (2*d)*(2*q*(2*q)) :=
        mul_le_mul_of_nonneg_left H (by have := large q hq (2*d);omega)
      _ = 2*q*(2*q*value q (2*d)) := by ring
      _ < 2*q*value q (2*d+1) := mul_lt_mul_of_pos_left (twice (2*d)) (by omega)
      _ < _ := twice (2*d+1)

def HasHeight (r : Rule) (H : ℤ) :=
  |r.u| ≤ H ∧ (∀ i < r.h, |r.c i| ≤ H) ∧
    (|r.u|=H ∨ ∃ i < r.h, |r.c i|=H)

theorem height (q : ℤ) (hq : 4 ≤ q) :
    HasHeight (rule (9*q+4)) (9*q+8) := by
  refine ⟨by change |(-3:ℤ)| ≤ _;exact abs_le.mpr (by omega),?_,.inr ⟨3,by change 3 < 4;decide,?_⟩⟩
  · intro i hi
    change i < 4 at hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp only [rule] <;> apply abs_le.mpr <;> omega
  · change |9*q+4+4| = _
    rw [abs_of_nonneg (by omega)];omega

/-- For each polynomial degree d there are arbitrarily high ordinary
five-coefficient rules with a gap and a minimal preperiod both above H^d. -/
theorem superpolynomial (d : ℕ) (N : ℤ) :
    ∃ r : Rule, ∃ H : ℤ, ∃ a : ℕ → ℤ,
      r.h=4 ∧ r.c 0 ≠ 0 ∧ r.total=1 ∧ HasHeight r H ∧ N ≤ H ∧
      Greedy r a ∧ PeriodicGaps a ∧ (∃ j, H^d < gap a j) ∧
      ∀ k p : ℕ, 0 < p → (∀ j, k ≤ j → gap a (j+p)=gap a j) → H^d < k := by
  obtain ⟨q,hq,hN,hs,_⟩ := realize (fun _ => 0) (fun _ => .inl rfl) (2*d) N
  obtain ⟨a,g⟩ := exists_greedy (r:=rule (9*q+4)) (by change (-3:ℤ) ≠ 1;decide)
  have gt := height_growth q hq d
  refine ⟨_,_,a,rfl,?_,sum_one _,height q hq,by omega,g,
    (periodic_iff g hq).mpr ⟨_,hs⟩,⟨(count q (2*d)).toNat-1,?_⟩,?_⟩
  · change 9*q+4-4 ≠ 0;omega
  · rw [exact_gap g hq (2*d) hs.1]
    exact gt
  · intro k p hp h
    have := (exact_preperiod g hq (2*d) hs).2 k p hp h
    have := count_ge q hq (2*d)
    omega

end SignedGreedy.Five
