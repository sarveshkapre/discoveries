module

public import ShiftWord

@[expose] public section

/-! The binomial part of the prime identity. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}

theorem walk_linear (n : ℕ) (f g : Obs) :
    walk n (f+g) = walk n f + walk n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, ih, up_add]; rfl

theorem walk_scale (n : ℕ) (c : ℤ) (f : Obs) :
    walk n (fun t => c * f t) = fun t => c * walk n f t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, ih, up_scale]; rfl

theorem pascal_step (n : ℕ) (X : ℕ → ℤ) :
    (∑ k ∈ range (n+1), (n.choose k:ℤ) * (X k + X (k+1))) =
    ∑ k ∈ range (n+1+1), ((n+1).choose k:ℤ) * X k := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_range_succ' (fun k => ((n+1).choose k:ℤ) * X k)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  have h : (∑ i ∈ range (n+1), (n.choose (i+1):ℤ) * X (i+1)) + X 0 =
      ∑ i ∈ range (n+1), (n.choose i:ℤ) * X i := by
    have e := sum_range_succ' (fun i => (n.choose i:ℤ) * X i) (n+1)
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)] at e
    simpa using e.symm
  rw [← h]
  ring

theorem append_walk (n a : ℕ) (f : Obs) (w : Word) :
    walk n f (w++[a]) =
      ∑ i ∈ range (n+1), (n.choose i:ℤ) * walk (n-i) (endAt (a+i) f) w := by
  induction n generalizing a f with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, ← walk_up, ih]
    rw [← pascal_step n (fun i => walk (n+1-i) (endAt (a+i) f) w)]
    refine sum_congr rfl (fun i hi => ?_)
    have : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [up_end, walk_linear, Pi.add_apply, walk_up, Nat.add_assoc,
      show n+1-i = n-i+1 by omega, show n+1-(i+1) = n-i by omega]
    rfl

theorem append_prime (hp : p.Prime) (a : ℕ) (f : Obs) (w : Word) :
    walk p f (w++[a]) ≡ walk p (endAt a f) w + f (w++[a+p]) [ZMOD (p:ℤ)] := by
  rw [append_walk,sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, walk, end_apply]
  apply Int.ModEq.add_right
  rw [Int.modEq_iff_dvd]
  have z : (walk p (endAt a f) w) =
      ∑ i ∈ range p, if i=0 then walk p (endAt a f) w else 0 := by
    simp [hp.pos]
  rw [z, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  by_cases eq : i=0
  · simp [eq]
  · rw [if_neg eq,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left
      (Int.ofNat_dvd.mpr (hp.dvd_choose_self eq (mem_range.mp hi))) _)

end Shift
