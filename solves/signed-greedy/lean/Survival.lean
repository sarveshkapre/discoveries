import Locality

open Finset
namespace SignedGreedy

variable {r : Rule} {a b : ℕ → ℤ}

/-- The tests depend solely on entries up to and including n. -/
theorem allowed_congr {n : ℕ} (eq : ∀ i ≤ n, a i = b i) (x : ℤ) :
    r.Allowed a n x ↔ r.Allowed b n x := by
  have mark (i) (hi : i+r.h ≤ n+1) (y : ℤ) : r.mark a i y = r.mark b i y := by
    unfold Rule.mark
    congr 1
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [eq _ (by omega)]
  have old (i) (hi : i+r.h ≤ n) : r.old a i = r.old b i := by
    unfold Rule.old; rw [eq _ hi, mark i (by omega)]
  unfold Rule.Allowed
  apply and_congr
  · apply forall_congr'
    intro i; apply imp_congr_right
    intro hi; rw [old i hi]
  · apply imp_congr_right
    intro hi; rw [mark _ (by omega)]
    apply and_congr_right; intro _
    apply forall_congr'
    intro j; apply imp_congr_right
    intro hj; rw [eq j hj]

private theorem trial_large (hu : r.u ≠ 1) (a : ℕ → ℤ) (n : ℕ) :
    ∃ x : ℤ, a n < x ∧ r.Allowed a n x := by
  let v := ∑ j ∈ range r.h, r.c j * a (n+1-r.h+j)
  let s := range (n+1)
  let w := fun i => |a i| + |r.old a i|
  let B := ∑ i ∈ s, w i
  have bounds (i) (hi : i ≤ n) : |a i| + |r.old a i| ≤ B :=
    single_le_sum (f := w) (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (mem_range.mpr (show i < n+1 by omega))
  let x := B + |v| + 1
  have big (i) (hi : i ≤ n) : a i < x ∧ r.old a i < x ∧ |a i|+|v| < x := by
    have w := bounds i hi
    have := abs_nonneg (a i); have := abs_nonneg (r.old a i)
    have := le_abs_self (a i); have := le_abs_self (r.old a i)
    have := abs_nonneg v
    unfold x; omega
  have away (t : ℤ) (ht : t ≠ 0) : B < |v+t*x| := by
    have t1 : 1 ≤ |t| := abs_pos.mpr ht
    have := big n le_rfl
    have := abs_nonneg (a n)
    have := abs_nonneg v
    have xp : 0 ≤ x := by omega
    have p := Int.mul_le_mul_of_nonneg_right t1 xp
    have q := abs_sub (v+t*x) v
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg xp] at q
    unfold x at *; linarith
  refine ⟨x, (big n le_rfl).1, fun i hi => ne_of_lt (big i (by omega)).2.1,
    fun _ => ⟨?_, ?_⟩⟩
  · intro e
    change v+r.u*x = x at e
    have z := away (r.u-1) (sub_ne_zero.mpr hu)
    rw [show v+(r.u-1)*x = 0 by linarith, abs_zero] at z
    have := bounds n le_rfl
    have := abs_nonneg (a n)
    have := abs_nonneg (r.old a n)
    omega
  · intro j hj e
    change v+r.u*x = a j at e
    have z := away r.u r.last
    rw [e] at z
    have := bounds j hj
    have := abs_nonneg (r.old a j)
    omega

private theorem can_step (hu : r.u ≠ 1) (a : ℕ → ℤ) (n : ℕ) :
    ∃ x, a n < x ∧ r.Allowed a n x ∧ ∀ y, a n < y → r.Allowed a n y → x ≤ y := by
  classical
  let P := fun d : ℕ => a n < a n + (d : ℤ) ∧ r.Allowed a n (a n + d)
  have ok : ∃ d, P d := by
    obtain ⟨x,hx,w⟩ := trial_large hu a n
    use (x-a n).toNat
    unfold P
    rw [show a n + ((x-a n).toNat : ℤ) = x by omega]
    exact ⟨hx,w⟩
  refine ⟨_, (Nat.find_spec ok).1, (Nat.find_spec ok).2, ?_⟩
  intro y hy val
  have good : P (y-a n).toNat := by
    unfold P
    rw [show a n + ((y-a n).toNat : ℤ) = y by omega]; exact ⟨hy,val⟩
  have := Nat.find_min' ok good
  omega

/-- Actual existence. When the last coefficient differs from one, no
finite prefix can rule out all trials. -/
theorem exists_greedy (hu : r.u ≠ 1) : ∃ a, Greedy r a := by
  classical
  choose step spec using can_step hu
  let F : ℕ → ℕ → ℤ := Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 1)
    (fun n b i => if i ≤ n then b i else step b n)
  let a := fun n => F n n
  have stable (n : ℕ) : ∀ i ≤ n, F n i = a i := by
    induction n with
    | zero =>
      intro i hi; have : i = 0 := by omega
      subst i; rfl
    | succ n ih =>
      intro i hi
      by_cases h : i ≤ n
      · change (if i ≤ n then F n i else step (F n) n) = a i
        rw [if_pos h]; exact ih i h
      · have : i = n+1 := by omega
        subst i; rfl
  have nx (n : ℕ) : a (n+1) = step (F n) n := by
    change (if n+1 ≤ n then F n (n+1) else step (F n) n) = _
    exact if_neg (by omega)
  refine ⟨a, rfl, strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro n; rw [nx]; exact (spec (F n) n).1
  · intro n
    rw [nx]; exact (allowed_congr (stable n) _).mp (spec (F n) n).2.1
  · intro n y hy ok
    rw [nx]; exact (spec (F n) n).2.2 y hy ((allowed_congr (stable n) _).mpr ok)

end SignedGreedy
