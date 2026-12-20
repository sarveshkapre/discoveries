import HannaMod3

/-!
Aligned interval extension to the coefficient results of PR #29. Checked with Lean 4.33.1.
No sorry/admit or new axiom declarations.
-/
namespace HannaMod3.IntervalExtension
open HannaMod3
open scoped BigOperators

def Anti (f : Section → ℤ) : Prop :=
  f .zero = 0 ∧ f .negA = -f .a ∧ f .plus = -f .b ∧ f .negR = -f .r

def nextWeight (f : Section → ℤ) (s : Section) : ℤ :=
  f (step0 s) + f (step1 s) + f (step2 s)

theorem anti_next (f : Section → ℤ) (h : Anti f) : Anti (nextWeight f) := by
  rcases h with ⟨hz, ha, hb, hr⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [nextWeight, step0, step1, step2, hz, ha, hb, hr] <;> ring

theorem anti_pre (f : Section → ℤ) (h : Anti f) (d : ℕ) :
    Anti (fun s => f (step s d)) := by
  rcases h with ⟨hz, ha, hb, hr⟩
  by_cases h0 : d = 0
  · simp [Anti, step, h0, step0, hz, ha, hb, hr]
  · by_cases h1 : d = 1
    · simp [Anti, step, h0, h1, step1, hz, ha, hb, hr]
    · simp [Anti, step, h0, h1, step2, hz, ha, hb, hr]

theorem digitWeight_shift (f : Section → ℤ) (k : ℕ) (s : Section) :
    digitWeight f (k+1) s = digitWeight (nextWeight f) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    change digitWeight f (k+1) (step0 s) + digitWeight f (k+1) (step1 s) +
      digitWeight f (k+1) (step2 s) = digitWeight (nextWeight f) k (step0 s) +
      digitWeight (nextWeight f) k (step1 s) + digitWeight (nextWeight f) k (step2 s)
    rw [ih (step0 s), ih (step1 s), ih (step2 s)]

structure PairDiff where
  p : ℤ
  q : ℤ
  r : ℤ

/-- Index k describes words of length k+1. -/
def pairDiff : ℕ → PairDiff
  | 0 => ⟨0,0,0⟩
  | k+1 => let v := pairDiff k
           ⟨1+v.p-v.q+v.r, 1-v.p+v.r, v.p+v.q+v.r⟩

theorem paired_formula (k : ℕ) (f : Section → ℤ) (h : Anti f) :
    digitWeight f (k+1) .c = f .g + f .one + (pairDiff k).p * f .a +
      (pairDiff k).q * f .b + (pairDiff k).r * f .r := by
  induction k generalizing f with
  | zero => simp [digitWeight, pairDiff, step0, step1, step2, h.1]
  | succ k ih =>
    rw [digitWeight_shift f (k+1) .c, ih (nextWeight f) (anti_next f h)]
    rcases h with ⟨hz, ha, hb, hr⟩
    simp only [nextWeight, step0, step1, step2, pairDiff, hz, ha, hb, hr]
    ring

theorem paired_sum (k : ℕ) : (pairDiff k).p + (pairDiff k).r + 1 = (2:ℤ)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pairDiff, pow_succ]
    omega

theorem paired_q_two (k : ℕ) : (pairDiff (k+2)).q = 2*(pairDiff k).q := by
  simp only [pairDiff]
  ring

theorem paired_q_even (m : ℕ) : (pairDiff (2*m)).q = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show 2*(m+1)=2*m+2 by omega, paired_q_two, ih]; ring

theorem paired_q_odd (m : ℕ) : (pairDiff (2*m+1)).q = (2:ℤ)^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+2 by omega, paired_q_two, ih, pow_succ]
    ring

def PairNonneg (v : PairDiff) : Prop := 0≤v.p ∧ 0≤v.q ∧ 0≤v.r

theorem pair_nonneg_two (k : ℕ) : PairNonneg (pairDiff k) ∧ PairNonneg (pairDiff (k+1)) := by
  induction k with
  | zero => unfold PairNonneg; decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rcases ih.1 with ⟨hp,hq,hr⟩
    unfold PairNonneg
    simp only [pairDiff]
    exact ⟨by omega, by omega, by omega⟩

theorem pair_nonneg (k : ℕ) : PairNonneg (pairDiff k) := (pair_nonneg_two k).1

def signedValue (z : ZMod 3) : ℤ := if z=1 then 1 else if z=2 then -1 else 0

def shiftedSigned (l h : ℕ) (s : Section) : ℤ := signedValue (readDigits l s h)

theorem shifted_anti (l h : ℕ) : Anti (shiftedSigned l h) := by
  induction l generalizing h with
  | zero =>
    change Anti (fun s => signedValue (output s))
    unfold Anti
    decide
  | succ l ih =>
    exact anti_pre (shiftedSigned l (h/3)) (ih (h/3)) (h%3)

theorem signed_value_bounds (z : ZMod 3) : -1 ≤ signedValue z ∧ signedValue z ≤ 1 := by
  unfold signedValue
  split
  · decide
  · split <;> decide

theorem read_zero_state (l h : ℕ) : readDigits l .zero h = 0 := by
  induction l generalizing h with
  | zero => rfl
  | succ l ih =>
    have hz : step .zero (h%3)=.zero := by simp [step,step0,step1,step2]
    rw [readDigits,hz,ih]

theorem read_zero_index (l : ℕ) (s : Section) : readDigits l s 0 = output s := by
  induction l generalizing s with
  | zero => rfl
  | succ l ih =>
    simp only [readDigits, Nat.zero_mod, Nat.zero_div, ih, step, if_true]
    cases s <;> rfl

theorem read_one_state (l h : ℕ) (hh : h<3^l) :
    readDigits l .one h = if h=0 then 1 else 0 := by
  induction l generalizing h with
  | zero =>
    have hz : h=0 := by simpa using hh
    subst h
    rfl
  | succ l ih =>
    have hq : h/3 < 3^l := by rw [pow_succ] at hh; omega
    by_cases hd : h%3=0
    · have hs : step .one (h%3)=.one := by simp [step,hd,step0]
      rw [readDigits,hs,ih _ hq]
      have he : h/3=0 ↔ h=0 := by omega
      simp [he]
    · have hs : step .one (h%3)=.zero := by simp [step,hd,step1,step2]
      rw [readDigits,hs,read_zero_state]
      have hn : h≠0 := by omega
      simp [hn]

/-- Index k again means actual word length k+1. -/
def blockBound (k : ℕ) : ℤ :=
  if (pairDiff k).q=0 then 2+(pairDiff k).p+(pairDiff k).r
  else 1+(pairDiff k).p+(pairDiff k).q+(pairDiff k).r

theorem blockBound_odd_length (m : ℕ) :
    blockBound (2*m) = 1+(2:ℤ)^(2*m) := by
  have hs := paired_sum (2*m)
  simp [blockBound, paired_q_even]
  omega

theorem blockBound_even_length (m : ℕ) :
    blockBound (2*m+1) = (2:ℤ)^(2*m+1)+(2:ℤ)^m := by
  have hs := paired_sum (2*m+1)
  have hq := paired_q_odd m
  have hn : (2:ℤ)^m ≠ 0 := pow_ne_zero _ (by decide)
  rw [blockBound,hq,if_neg hn]
  omega

theorem shifted_signed_bound (k l h : ℕ) (hh : h<3^l) :
    -blockBound k ≤ digitWeight (shiftedSigned l h) (k+1) .c ∧
      digitWeight (shiftedSigned l h) (k+1) .c ≤ blockBound k := by
  rw [paired_formula k (shiftedSigned l h) (shifted_anti l h)]
  rcases pair_nonneg k with ⟨hp,hq,hr⟩
  by_cases hz : h=0
  · subst h
    have hg : shiftedSigned l 0 .g=1 := by
      unfold shiftedSigned; rw [read_zero_index]; decide
    have ho : shiftedSigned l 0 .one=1 := by
      unfold shiftedSigned; rw [read_zero_index]; decide
    have ha : shiftedSigned l 0 .a=1 := by
      unfold shiftedSigned; rw [read_zero_index]; decide
    have hb : shiftedSigned l 0 .b= -1 := by
      unfold shiftedSigned; rw [read_zero_index]; decide
    have hrr : shiftedSigned l 0 .r=1 := by
      unfold shiftedSigned; rw [read_zero_index]; decide
    rw [hg,ho,ha,hb,hrr]
    unfold blockBound
    by_cases hq0 : (pairDiff k).q=0 <;> simp [hq0] <;> omega
  · have ho : shiftedSigned l h .one=0 := by
      unfold shiftedSigned
      rw [read_one_state l h hh, if_neg hz]
      decide
    have bounds (s : Section) : -1≤shiftedSigned l h s ∧ shiftedSigned l h s≤1 :=
      signed_value_bounds _
    have mb (v z : ℤ) (hv : 0≤v) (hz' : -1≤z ∧ z≤1) : -v≤v*z ∧ v*z≤v := by
      exact ⟨by simpa using mul_le_mul_of_nonneg_left hz'.1 hv,
        by simpa using mul_le_mul_of_nonneg_left hz'.2 hv⟩
    have hgb := bounds .g
    have hab := mb _ _ hp (bounds .a)
    have hbb := mb _ _ hq (bounds .b)
    have hrb := mb _ _ hr (bounds .r)
    rw [ho]
    unfold blockBound
    by_cases hq0 : (pairDiff k).q=0 <;> simp [hq0] <;> omega

theorem shifted_signed_attained (k : ℕ) :
    ∃ l h : ℕ, h<3^l ∧ digitWeight (shiftedSigned l h) (k+1) .c = blockBound k := by
  by_cases hq0 : (pairDiff k).q=0
  · refine ⟨0,0,by decide,?_⟩
    rw [paired_formula k _ (shifted_anti 0 0)]
    have hg : shiftedSigned 0 0 .g=1 := by decide
    have ho : shiftedSigned 0 0 .one=1 := by decide
    have ha : shiftedSigned 0 0 .a=1 := by decide
    have hb : shiftedSigned 0 0 .b= -1 := by decide
    have hr : shiftedSigned 0 0 .r=1 := by decide
    rw [hg,ho,ha,hb,hr]
    simp [blockBound,hq0] <;> ring
  · refine ⟨2,8,by decide,?_⟩
    rw [paired_formula k _ (shifted_anti 2 8)]
    have hg : shiftedSigned 2 8 .g=1 := by decide
    have ho : shiftedSigned 2 8 .one=0 := by decide
    have ha : shiftedSigned 2 8 .a=1 := by decide
    have hb : shiftedSigned 2 8 .b=1 := by decide
    have hr : shiftedSigned 2 8 .r=1 := by decide
    rw [hg,ho,ha,hb,hr]
    simp [blockBound,hq0] <;> ring

private theorem sumThreeLocal (f : ℕ → ℤ) (m : ℕ) :
    (∑ n ∈ Finset.range (3*m), f n) =
      ∑ j ∈ Finset.range m, (f (3*j) + f (3*j+1) + f (3*j+2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3*(m+1)=(3*m+2)+1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

theorem shifted_sum (f : ZMod 3 → ℤ) (k l h : ℕ) (s : Section) :
    digitWeight (fun t => f (readDigits l t h)) k s =
      ∑ n ∈ Finset.range (3^k), f (readDigits (k+l) s (n+3^k*h)) := by
  induction k generalizing s with
  | zero => simp [digitWeight]
  | succ k ih =>
    rw [digitWeight, ih (step0 s), ih (step1 s), ih (step2 s),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      pow_succ, show 3^k * 3 = 3 * 3^k by ring, sumThreeLocal]
    apply Finset.sum_congr rfl
    intro n _
    have hread (d : ℕ) (hd : d<3) :
        readDigits (k+1+l) s (3*n+d+3*3^k*h) =
          readDigits (k+l) (step s d) (n+3^k*h) := by
      rw [show k+1+l=k+l+1 by omega,
        show 3*n+d+3*3^k*h=3*(n+3^k*h)+d by ring, readDigits]
      have hm : (3*(n+3^k*h)+d)%3=d := by omega
      have hq : (3*(n+3^k*h)+d)/3=n+3^k*h := by omega
      rw [hm,hq]
    have h0 := hread 0 (by decide)
    have h1 := hread 1 (by decide)
    have h2 := hread 2 (by decide)
    simp [step] at h0 h1 h2
    simp [h0,h1,h2]

theorem hanna_shifted_sum (a : PowerSeries ℤ)
    (ha0 : PowerSeries.coeff 0 a=1) (ha1 : PowerSeries.coeff 1 a=1)
    (hd : ∀ n : ℕ, 1<n → (2*(n:ℤ))*PowerSeries.coeff n (a^(2*n)) =
      (2*(n:ℤ)-1)*PowerSeries.coeff n (a^(2*n+1)))
    (f : ZMod 3 → ℤ) (k l h : ℕ) (hh : h<3^l) :
    digitWeight (fun t => f (readDigits l t h)) k .c =
      ∑ n ∈ Finset.range (3^k), f (↑(PowerSeries.coeff (R := ℤ) (n+3^k*h) a) : ZMod 3) := by
  rw [shifted_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hbound : n+3^k*h < 3^(k+l) := by
    rw [pow_add]
    calc
      n+3^k*h < 3^k+3^k*h := Nat.add_lt_add_right hn' _
      _ = 3^k*(h+1) := by ring
      _ ≤ 3^k*3^l := Nat.mul_le_mul_left _ (by omega)
  rw [hanna_residue_by_digits a ha0 ha1 hd (k+l) _ hbound]

/-- The bound on the actual coefficients (not only on digit words). -/
theorem hanna_shifted_signed_bound (a : PowerSeries ℤ)
    (ha0 : PowerSeries.coeff 0 a=1) (ha1 : PowerSeries.coeff 1 a=1)
    (hd : ∀ n : ℕ, 1<n → (2*(n:ℤ))*PowerSeries.coeff n (a^(2*n)) =
      (2*(n:ℤ)-1)*PowerSeries.coeff n (a^(2*n+1)))
    (k l h : ℕ) (hh : h<3^l) :
    let S : ℤ := (∑ n ∈ Finset.range (3^(k+1)),
      signedValue (↑(PowerSeries.coeff (R := ℤ) (n+3^(k+1)*h) a) : ZMod 3));
    -blockBound k ≤ S ∧ S ≤ blockBound k := by
  dsimp only
  rw [← hanna_shifted_sum a ha0 ha1 hd signedValue (k+1) l h hh]
  exact shifted_signed_bound k l h hh

theorem digitWeight_mono (f g : Section → ℤ) (hf : ∀ s, f s≤g s) (k : ℕ) (s : Section) :
    digitWeight f k s ≤ digitWeight g k s := by
  induction k generalizing s with
  | zero => exact hf s
  | succ k ih =>
    simp only [digitWeight]
    have h0 := ih (step0 s)
    have h1 := ih (step1 s)
    have h2 := ih (step2 s)
    omega

theorem shifted_nonzero_bound (k l h : ℕ) :
    digitWeight (fun s => if readDigits l s h=0 then 0 else 1) k .c ≤ nonzeroCount k := by
  unfold nonzeroCount countNonzeroFrom
  apply digitWeight_mono
  intro s
  have hiff : output s=0 ↔ s=.zero := by cases s <;> decide
  by_cases hz : output s=0
  · have hs := hiff.mp hz
    subst s
    simp [read_zero_state,output]
  · rw [if_neg hz]
    split <;> omega

#print axioms paired_formula
#print axioms blockBound_odd_length
#print axioms blockBound_even_length
#print axioms shifted_signed_bound
#print axioms shifted_signed_attained
#print axioms hanna_shifted_sum
#print axioms hanna_shifted_signed_bound
#print axioms shifted_nonzero_bound
end HannaMod3.IntervalExtension
