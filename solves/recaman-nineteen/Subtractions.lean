import Asymptotic
namespace WitnessDescent.Sequence
open Filter Finset

/-- Count the actual subtraction steps, with step sizes from 1 through N. -/
def S (N : ℕ) : ℕ := #{j ∈ range N | a (j+1) < a j}

noncomputable def balance (n : ℕ) : ℝ := (n:ℝ)-2*S n

lemma next (n : ℕ) : (a (n+1):ℝ) = (a n:ℝ) +
    ((n:ℝ)+1) * (balance (n+1)-balance n) := by
  have inc : S (n+1) = S n + if a (n+1)<a n then 1 else 0 := by
    simp only [S,range_add_one,filter_insert]
    split <;> simp [notMem_mono (filter_subset _ (range n)) (notMem_range_self)]
  unfold balance
  rw [inc,step]
  split
  · rw [if_neg (by omega)]
    push_cast
    ring
  · rw [if_pos (by omega)]
    push_cast
    ring

lemma half (n : ℕ) : 2*S n ≤ n := by
  have h : 0 ≤ balance n ∧ (a n:ℝ) ≤ (n:ℝ)*balance n := by
    induction n with
    | zero => simp [balance,S]
    | succ n ih =>
      have ha : 0 ≤ (a (n+1):ℝ) := by exact_mod_cast nonneg _
      have lt : (a (n+1):ℝ) ≤ ((n:ℝ)+1)*balance (n+1) := by
        rw [next]; linarith [ih.1,ih.2]
      constructor
      · by_contra! h
        nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      · push_cast; exact lt
  have he : 2*(S n:ℝ) ≤ n := sub_nonneg.mp h.1
  exact_mod_cast he

lemma smoothed {c : ℝ} (hc : 1/38 < c) :
    ∃ K : ℕ, ∀ n ≥ K, balance n ≤ 2*c*n+K := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (eventual hc)
  let K := m+1
  have h : ∀ n ≥ K, (a n:ℝ) ≤ c*n*n := by
    intro n hn
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [mul_assoc,← pow_two]
    exact (div_le_iff₀ (pow_pos hpos 2)).mp (hm n (by omega))
  have hh : ∀ n ≥ K, (n:ℝ)*(balance n-c*n-K) ≤ a n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base =>
      have h0 : balance K ≤ K := by unfold balance; linarith [Nat.cast_nonneg (α:=ℝ) (S K)]
      have h1 : (0:ℝ) ≤ c*K := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
        (by exact_mod_cast nonneg K)
    | succ n hn ih =>
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hi : balance n-c*n-K ≤ c*n :=
        (mul_le_mul_iff_right₀ hn').mp (by linarith only [h n hn,ih])
      rw [next]
      push_cast
      linarith [mul_nonneg (show 0 ≤ c by linarith) hn'.le]
  refine ⟨K,fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_iff_right₀ hn').mp
  linarith only [hh n hn,h n hn]


/-- A lower density bound. No assumption that a density exists. -/
theorem lower_density :
    9 / 19 ≤ liminf (fun n : ℕ => (S n:ℝ) / (n:ℝ)) atTop := by
  have hi : ∀ n : ℕ, (S n:ℝ)/(n:ℝ) ≤ 1 := by
    intro n
    by_cases he : n = 0
    · simp [he]
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ hp).2
    rw [one_mul]
    exact_mod_cast (show S n ≤ n by have := half n; omega)
  have lo : ∀ᶠ n : ℕ in atTop, 0 ≤ (S n:ℝ)/(n:ℝ) :=
    Eventually.of_forall (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_le atTop hi)
    (isBoundedUnder_of_eventually_ge lo)).2
  intro y hy
  let c := (1/38 + (1/2-y))/2
  have hc : 1/38 < c := by unfold c; linarith
  have hv : 0 < 1-2*y-2*c := by unfold c; linarith
  obtain ⟨K,hK⟩ := smoothed hc
  obtain ⟨m,hm⟩ := exists_nat_gt ((K:ℝ)/(1-2*y-2*c))
  rw [div_lt_iff₀ hv] at hm
  refine eventually_atTop.2 ⟨K+m+1,fun n hn => ?_⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hb := hK n (by omega)
  unfold balance at hb
  apply (le_div_iff₀ hp).2
  linarith only [hb,hm,mul_le_mul_of_nonneg_right hn' hv.le]

end WitnessDescent.Sequence
