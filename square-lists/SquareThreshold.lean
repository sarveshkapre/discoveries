module

public import SquareLoss

@[expose] public section

/-!
# The first loss beyond the pair formula

Three copies of ceil(n/3), followed by a balanced split of what is left.
The rounding of the last two entries matters for n ≡ 2 modulo three.
-/

namespace SquareLists
open Finset

def peak (n : ℕ) := (n+2)/3
def small (n : ℕ) := (n-peak n)/2
def medium (n : ℕ) := n-peak n-small n

def firstFive (n : ℕ) : Front := (peak n,peak n,peak n,medium n,small n)

def secondEdge (n : ℕ) : ℤ := frontCost (firstFive n)

lemma first_mem {n : ℕ} (hn : 12 ≤ n) : firstFive n ∈ fronts n := by
  rw [firstFive,front_iff]
  unfold medium small peak
  omega

def secondFive (n : ℕ) : Front := (peak n,peak n,peak n,peak n,peak n-2)

lemma second_mem {n : ℕ} (hn : 12 ≤ n) (he : n%3 = 1) : secondFive n ∈ fronts n := by
  rw [secondFive,front_iff]
  unfold peak
  omega

lemma second_cost {n : ℕ} (hn : 12 ≤ n) (he : n%3 = 1) :
    frontCost (secondFive n) = secondEdge n+2 := by
  have h : (medium n:ℤ) = (peak n:ℤ)-1 ∧ (small n:ℤ) = (peak n:ℤ)-1 ∧ 2 ≤ peak n := by
    unfold medium small peak
    omega
  rw [secondFive,frontCost,secondEdge,firstFive,frontCost,h.1,h.2.1,Nat.cast_sub h.2.2]
  push_cast
  ring

/-- Below the cost of increasing the largest side, the first three
entries equal ceil(n/3), leaving at most two possible fronts. -/
theorem early_five {n : ℕ} (hn : 12 ≤ n) {f : Front} (hf : f ∈ fronts n)
    (h : frontCost f ≤ secondEdge n + 2*peak n) :
    f = firstFive n ∨ (n%3 = 1 ∧ f = secondFive n) := by
  obtain ⟨a,x,b,y,c⟩ := f
  obtain ⟨_,hax,hxb,hby,hyc,hc,he⟩ := front_iff.mp hf
  let m : ℤ := peak n
  let d : ℤ := medium n
  let e : ℤ := small n
  have h0 : 4 ≤ m ∧ m ≤ b ∧ n ≤ 3*m ∧ m+d+e = n ∧ e ≤ d ∧ d ≤ e+1 := by
    unfold m d e medium small peak
    omega
  have h₁ := pow_le_pow_left₀ (Int.natCast_nonneg b) (show (b:ℤ) ≤ a by omega) 2
  have h₂ := pow_le_pow_left₀ (Int.natCast_nonneg b) (show (b:ℤ) ≤ x by omega) 2
  change (a:ℤ)^2+(x:ℤ)^2+(b:ℤ)^2+(y:ℤ)^2+(c:ℤ)^2-5 ≤ m^2+m^2+m^2+d^2+e^2-5+2*m at h
  have h₃ : (d-e)^2 ≤ 1 := by
    rcases (show d=e ∨ d=e+1 by omega) with heq|heq <;> rw [heq] <;> ring_nf <;> decide
  have h₄ : (b:ℤ)+y+c = m+d+e := by omega
  have h₅ : 2*((a:ℤ)^2-(b:ℤ)^2)+2*((x:ℤ)^2-(b:ℤ)^2)+
      ((b:ℤ)-m)*(7*((b:ℤ)+m)-2*n)+((y:ℤ)-c)^2 ≤ 4*m+1 := by
    have hz : ((y:ℤ)+c)^2 = (m+d+e-b)^2 := by rw [show (y:ℤ)+c = m+d+e-b by omega]
    have ht := congrArg (fun v => v*((b:ℤ)-m)) h0.2.2.2.1
    linarith only [ht,h,hz,h₃]
  have hbm : (b:ℤ) = m := by
    by_contra h'
    have hw : 1 ≤ (b:ℤ)-m := by omega
    have hk : 8*m ≤ 7*((b:ℤ)+m)-2*n := by omega
    linarith only [h₅,h₁,h₂,h0.1,sq_nonneg ((y:ℤ)-c),mul_le_mul hw hk (by omega) (by omega)]
  rw [hbm] at h₅ h₁ h₂
  have ham : (a:ℤ) = m := by
    by_contra h'
    have hw : m+1 ≤ (a:ℤ) := by omega
    linarith only [h₅,h₂,pow_le_pow_left₀ (by omega : 0 ≤ m+1) hw 2,
      sq_nonneg ((y:ℤ)-c),h0.1]
  unfold firstFive secondFive
  simp only [Prod.mk.injEq]
  unfold m d e at *
  unfold medium small peak at *
  omega

theorem unique_five {n : ℕ} (hn : 12 ≤ n) {f : Front} (hf : f ∈ fronts n)
    (h : frontCost f ≤ secondEdge n) : f = firstFive n := by
  rcases early_five hn hf (by omega) with he|⟨he,rfl⟩
  · exact he
  rw [second_cost hn he] at h
  omega

lemma rounded_cost (n : ℕ) :
    5*(n:ℤ)^2 ≤ 9*(secondEdge n+5) ∧
    9*(secondEdge n+5) ≤ 5*(n:ℤ)^2 + 8*n + 14 := by
  let a : ℤ := peak n
  let b : ℤ := medium n
  let c : ℤ := small n
  change 5*(n:ℤ)^2 ≤ 9*(a^2+a^2+a^2+b^2+c^2-5+5) ∧
    9*(a^2+a^2+a^2+b^2+c^2-5+5) ≤ 5*(n:ℤ)^2+8*n+14
  have eqn : (3*a=n ∧ 3*b=n ∧ 3*c=n) ∨
      (3*a=(n:ℤ)+2 ∧ 3*b=(n:ℤ)-1 ∧ 3*c=(n:ℤ)-1) ∨
      (3*a=(n:ℤ)+1 ∧ 3*b=(n:ℤ)+1 ∧ 3*c=(n:ℤ)-2) := by
    unfold a b c medium small peak
    omega
  rcases eqn with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩ <;>
    constructor <;> linarith only [congrArg (fun z => z^2) ha,congrArg (fun z => z^2) hb,
      congrArg (fun z => z^2) hc,Int.natCast_nonneg n]

theorem broad_at_second {n : ℕ} (hn : 360 ≤ n) {D : ℤ} (h : D ≤ secondEdge n) :
    broad n D := by
  refine ⟨by omega,?_⟩
  have hx : 360 ≤ (n:ℤ) := by omega
  linarith only [h,(rounded_cost n).2,hx,sq_nonneg ((n:ℤ)-360)]

theorem exact_correction {n : ℕ} (hn : 12 ≤ n) {D : ℤ} (h : D ≤ secondEdge n) :
    correction n D = if D = secondEdge n then 1 else 0 := by
  unfold correction
  rw [sum_eq_single_of_mem (firstFive n) (first_mem hn)]
  · change P (D - secondEdge n) = _
    split
    · rename_i he
      rw [he,sub_self,P_zero]
    · rename_i he
      exact P_neg (sub_neg.mpr (lt_of_le_of_ne h he))
  intro f hf hne
  apply P_neg
  exact sub_neg.mpr (lt_of_not_ge fun ht => hne (unique_five hn hf (ht.trans h)))

/-- The first departure from the pair profile is exactly one and occurs
at an explicit deficit depending on n modulo three. -/
theorem second_jump {n r : ℕ} (hn : 360 ≤ n) (h : edge n+r ≤ secondEdge n) :
    count n (edge n+r) = count (n-1) (edge n+r) + profile (n%2) r +
      if edge n+r = secondEdge n then 1 else 0 := by
  rw [broad_profile (broad_at_second hn h),exact_correction (by omega) h]

theorem second_after_first {n : ℕ} (hn : 12 ≤ n) : edge n < secondEdge n := by
  have h := twice_edge n
  have hh : 12 ≤ (n:ℤ) := by omega
  linarith only [h,(rounded_cost n).1,hh,sq_nonneg ((n:ℤ)-12),
    show ((n%2:ℕ):ℤ) ≤ 1 by omega]

/-- Explicit checks of the three residue classes. -/
example : secondEdge 360 = 71995 ∧ secondEdge 361 = 72718 ∧ secondEdge 362 = 72959 := by
  decide +kernel

/-- The second correction starts with one partition sequence for two
residue classes, and two shifted copies for the third. -/
theorem early_correction {n : ℕ} (hn : 12 ≤ n) {D : ℤ}
    (h : D ≤ secondEdge n + 2*peak n) :
    correction n D = P (D-secondEdge n) +
      if n%3 = 1 then P (D-secondEdge n-2) else 0 := by
  unfold correction
  rw [← add_sum_erase _ _ (first_mem hn)]
  change P (D-secondEdge n) + _ = _
  congr 1
  have hz (f : Front) (hf : f ∈ (fronts n).erase (firstFive n))
      (hh : ¬(n%3 = 1 ∧ f = secondFive n)) : P (D-frontCost f) = 0 := by
    obtain ⟨hne,hf⟩ := mem_erase.mp hf
    apply P_neg
    by_contra! ht
    exact hh ((early_five hn hf (by omega)).resolve_left hne)
  split
  · rename_i he
    have hne : secondFive n ≠ firstFive n := by
      intro hi
      have ht := second_cost hn he
      rw [hi,← show secondEdge n = frontCost (firstFive n) from rfl] at ht
      omega
    rw [sum_eq_single_of_mem _ (mem_erase.mpr ⟨hne,second_mem hn he⟩)]
    · rw [second_cost hn he,← sub_sub]
    exact fun f hf h' => hz f hf (fun t => h' t.2)
  · rename_i he
    exact sum_eq_zero fun f hf => hz f hf fun t => he t.1

theorem early_profile {n r : ℕ} (hn : 510 ≤ n)
    (h : edge n+r ≤ secondEdge n + 2*peak n) :
    count n (edge n+r) = count (n-1) (edge n+r) + profile (n%2) r +
      (P (edge n+r-secondEdge n) +
        if n%3 = 1 then P (edge n+r-secondEdge n-2) else 0) := by
  have hb : broad n (edge n+r) := by
    refine ⟨by omega,?_⟩
    have hm : 3*(peak n:ℤ) ≤ (n:ℤ)+2 := by unfold peak; omega
    have hh : 510 ≤ (n:ℤ) := by omega
    linarith only [h,hm,hh,(rounded_cost n).2,sq_nonneg ((n:ℤ)-510)]
  rw [broad_profile hb,early_correction (by omega) h]

end SquareLists
