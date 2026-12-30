module

public import QuetDegree
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section

/-!
# Executable evaluation of a block polynomial

The data of the proof are the values at 0,...,D. Use integer forward
differences and binomial coefficients whose smaller index is at most D.
None of the loops for order k depend on the size of the requested offset.
-/

namespace Quet.Fast
open Finset Polynomial
open scoped fwdDiff

/-- Store the first m values for subsequent lookups. -/
def table (m : ℕ) (f : Inputs) : Array ℕ :=
  Array.ofFn (fun i : Fin m => f i)

/-- Separate lookup from construction. Passing a function that builds
the array on every access would repeat all the lower-order calls. -/
def readAt (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

lemma table_lt {m i : ℕ} (hi : i < m) (f : Inputs) : readAt (table m f) i = f i := by
  simp [readAt,table,hi]

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => isum f n + f n

lemma isum_eq (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,ih,sum_range_succ]

def bin (t h : ℕ) : ℤ := (t.descFactorial h / h.factorial : ℕ)

lemma bin_eq (t h : ℕ) : bin t h = t.choose h := by
  rw [bin,← Nat.choose_eq_descFactorial_div_factorial]

def difference (f : Inputs) (h : ℕ) : ℤ :=
  isum (fun j => (-1:ℤ)^(h-j) * bin h j * f j) (h+1)

lemma difference_eq {f : Inputs} {P : ℚ[X]} {h : ℕ}
    (hf : ∀ j ≤ h, P.eval (j:ℚ) = (f j:ℚ)) :
    (difference f h : ℚ) = (fwdDiff 1)^[h] P.eval 0 := by
  rw [difference,isum_eq,Int.cast_sum,fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro j hj
  have hs := hf j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  simp [bin_eq,hs,zsmul_eq_mul]

def extrapolate (d t : ℕ) (f : Inputs) : ℕ :=
  let v := table (d+1) f
  (isum (fun h => bin t h * difference (readAt v) h) (d+1)).toNat

lemma newton {P : ℚ[X]} {d : ℕ} (hd : P.natDegree ≤ d) (t : ℕ) :
    (∑ h ∈ range (d+1), (t.choose h:ℚ) * (fwdDiff 1)^[h] P.eval 0) = P.eval (t:ℚ) := by
  have ht := shift_eq_sum_fwdDiff_iter (1:ℚ) P.eval t 0
  simp only [nsmul_eq_mul,mul_one,zero_add] at ht
  rw [ht]
  rcases le_total d t with h | h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    have hi' : P.natDegree < i := by simp only [mem_range] at hi; omega
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hi']
    simp
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    have hi' : t < i := by simp only [mem_range] at hi; omega
    simp [Nat.choose_eq_zero_of_lt hi']

lemma extrapolate_eq {f : Inputs} {P : ℚ[X]} {d : ℕ} (hd : P.natDegree ≤ d)
    (hf : ∀ j ≤ d, P.eval (j:ℚ) = (f j:ℚ)) {t v : ℕ} (ht : P.eval (t:ℚ) = (v:ℚ)) :
    extrapolate d t f = v := by
  let w := readAt (table (d+1) f)
  have he : (isum (fun h => bin t h * difference w h) (d+1) : ℚ) = v := by
    rw [isum_eq,Int.cast_sum,← ht,← newton hd]
    apply sum_congr rfl
    intro h hh
    rw [Int.cast_mul,bin_eq,Int.cast_natCast]
    congr 1
    apply difference_eq
    intro j hj
    have h' := mem_range.mp hh
    rw [hf j (by omega)]
    exact congrArg (fun i : ℕ => (i:ℚ)) (table_lt (by omega : j < d+1) f).symm
  have h' : isum (fun h => bin t h * difference w h) (d+1) = (v:ℤ) := by exact_mod_cast he
  exact (congrArg Int.toNat h').trans (Int.toNat_natCast _)

def subtotal (f : Inputs) : Inputs
  | 0 => 0
  | n+1 => subtotal f n + f n

lemma subtotal_eq (f : Inputs) (t : ℕ) : subtotal f t = ∑ i ∈ range t, f i := by
  induction t with
  | zero => simp [subtotal]
  | succ n ih => rw [subtotal,ih,sum_range_succ]

/-- A coordinate beyond the end of a table is never needed. -/
lemma table_ge {m i : ℕ} (hi : m ≤ i) (f : Inputs) : readAt (table m f) i = 0 := by
  simp [readAt,table,hi]

def binomTerm (t : ℕ) : ℕ := t.descFactorial 2 / Nat.factorial 2

/-- The two lowest nonconstant orders dominate the work of a recursive
call. Use the exact quadratic formula at order two. -/
lemma jump_one (t : ℕ) (x : Inputs) : jump 1 t x = t*x 0 := by
  rw [jump_succ]
  simp [jump]

lemma jump_two (t : ℕ) (x : Inputs) :
    jump 2 t x = t*x 0*x 1 + binomTerm t * (x 0)^2 := by
  have h : 2 * jump 2 t x + t*x 0^2 = 2*t*x 0*x 1 + t^2*x 0^2 := by
    induction t with
    | zero => simp [jump_succ]
    | succ t ih =>
      have ht : jump 2 (t+1) x = jump 2 t x + x 0 * (x 1 + t*x 0) := by
        rw [jump_succ,jump_succ,sum_range_succ,jump_one]
        simp [child,jump_one]
      rw [ht]
      nlinarith only [ih]
  have hb : 2 * binomTerm t + t = t^2 := by
    have he : 2 * binomTerm t = t*(t-1) := by
      rw [binomTerm,← Nat.choose_eq_descFactorial_div_factorial]
      simpa [Nat.factorial,Nat.descFactorial,mul_comm] using
        (Nat.descFactorial_eq_factorial_mul_choose t 2).symm
    rw [he]
    cases t with
    | zero => decide
    | succ t => simp; ring
  nlinarith only [h,congrArg (fun n => n*x 0^2) hb]

/-- The four increments determine the quartic with zero constant term. -/
def quartic (t : ℕ) (f : Inputs) : ℕ :=
  let p : ℤ := f 0
  let q : ℤ := f 1
  let r : ℤ := f 2
  let s : ℤ := f 3
  (bin t 1*p + bin t 2*(q-p) + bin t 3*(r-2*q+p) + bin t 4*(s-3*r+3*q-p)).toNat

lemma quartic_eq (t : ℕ) (f : Inputs) : quartic t f = extrapolate 4 t (subtotal f) := by
  unfold quartic extrapolate
  dsimp only
  congr 1
  norm_num [difference,isum,table_lt,subtotal,bin_eq,Nat.choose]
  ring

def thirdIncrement (x : Inputs) (i : ℕ) :=
  let a := x 0
  let b := x 1 + i*a
  let c := x 2 + (i*a*x 1 + binomTerm i * a^2)
  a*b*c + binomTerm a*b^2

lemma jump_three (t : ℕ) (x : Inputs) : quartic t (thirdIncrement x) = jump 3 t x := by
  obtain ⟨P,hd,he⟩ := jump_polynomial 3 x
  change P.natDegree ≤ 4 at hd
  rw [quartic_eq]
  refine extrapolate_eq hd ?_ (he t)
  intro s _
  rw [he,jump_succ,subtotal_eq]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [jump_two]
  simp [thirdIncrement,child,jump_one,jump_two]

/-- Evaluate precisely 2^j increments at order j+1. -/
def fastJump (k t : ℕ) (x : Inputs) : ℕ :=
  match k with
  | 0 => t
  | j+1 =>
    if j = 0 then t * x 0 else
    if j = 1 then t*x 0*x 1 + binomTerm t * (x 0)^2 else
    if j = 2 then quartic t (thirdIncrement x) else
    let w := table (2^j) fun i =>
      fastJump j (x 0) (readAt (table j fun u =>
        if _ : u < j then x (u+1) + fastJump (u+1) i x else 0))
    extrapolate (2^j) t (subtotal (readAt w))
termination_by k

theorem fastJump_eq (k t : ℕ) (x : Inputs) : fastJump k t x = jump k t x := by
  induction k using Nat.strong_induction_on generalizing t x with
  | ind k ih =>
    cases k with
    | zero => simp [fastJump,jump]
    | succ j =>
      rw [fastJump]
      split
      · subst j
        exact (jump_one _ _).symm
      split
      · subst j
        exact (jump_two _ _).symm
      split
      · subst j
        exact jump_three _ _
      obtain ⟨P,hd,he⟩ := jump_polynomial (j+1) x
      change P.natDegree ≤ 2^j at hd
      refine extrapolate_eq (P := P) hd ?_ (he t)
      intro s hs
      rw [he,subtotal_eq,jump_succ]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [table_lt ((mem_range.mp hi).trans_le hs),ih j (by omega)]
      congr 1
      funext u
      by_cases hu : u < j
      · rw [table_lt hu,child,dite_eq_left hu,ite_eq_left hu,ih _ (by omega)]
      · rw [table_ge (le_of_not_gt hu),child,ite_eq_right hu]

end Quet.Fast
