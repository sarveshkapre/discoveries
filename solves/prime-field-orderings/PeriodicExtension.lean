import InverseBudget

namespace PrimeWalk

variable {p : ℕ} [Fact p.Prime]

/-- A gap of k consecutive vertices after time i. -/
def Outside (V : Finset (ZMod p)) (f : ℤ → ZMod p) (k i : ℤ) :=
  ∀ j : ℤ, 0 < j → j ≤ k → f (i+j) ∉ V

/-- In a walk with displacement s every k steps, any run outside V
of length k implies such a run with its immediate predecessor in V.
For the application, distinctness within each window follows from the
nonvanishing cyclic interval sums of the word. -/
theorem periodic_extension (V : Finset (ZMod p)) (f : ℤ → ZMod p) (k : ℤ)
    (hk : 0 < k) (hV : V.Nonempty) {s : ZMod p} (hs : s ≠ 0)
    (hshift : ∀ i, f (i+k) = f i + s) {t : ℤ} (ht : Outside V f k t) :
    ∃ i, f i ∈ V ∧ Outside V f k i := by
  obtain ⟨x,hx⟩ := hV
  by_contra! h
  have miss (i) (hi : Outside V f k i) : f i ∉ V := fun hg => h i hg hi
  have back (i) (hi : Outside V f k i) : Outside V f k (i-1) := by
    intro j hj hkj
    by_cases he : j = 1
    · rw [he,sub_add_cancel]
      exact miss i hi
    rw [show i-1+j=i+(j-1) by omega]
    exact hi (j-1) (by omega) (by omega)
  have all (n : ℕ) : Outside V f k (t-n) := by
    induction n with
    | zero => simpa using ht
    | succ n ih => simpa [sub_sub] using back _ ih
  have at_multiple (m : ℕ) : f (t-m*k) = f t - (m : ZMod p)*s := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub, Nat.cast_succ,add_mul,one_mul,← sub_sub,
        ← ih]
      exact eq_sub_of_add_eq (by rw [← hshift,sub_add_cancel])
  let m := ((f t-x)/s).val
  have hmk : 0 ≤ (m : ℤ)*k := by positivity
  have hi := all ((m : ℤ)*k).toNat
  rw [Int.toNat_of_nonneg hmk] at hi
  apply miss _ hi
  rw [at_multiple]
  simpa [m, div_mul_cancel₀ _ hs] using hx

end PrimeWalk
#print axioms PrimeWalk.periodic_extension
