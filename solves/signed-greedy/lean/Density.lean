import Counterexample
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

open Finset Filter
namespace SignedGreedy.Six

/-- For an increasing sequence starting at 1 no index i ≥ x can
contribute to the count through x. -/
def countTo (a : ℕ → ℤ) (x : ℕ) :=
  ((range x).filter (fun i => a i ≤ x)).card

variable {a : ℕ → ℤ}
theorem atTerm (g : Greedy rule a) (i : ℕ) : countTo a (a i).toNat = i+1 := by
  have e : ((range (a i).toNat).filter (fun j => a j ≤ ((a i).toNat:ℤ))) =
      range (i+1) := by
    ext j
    have h := g.lower i
    rw [mem_filter,mem_range,mem_range,Int.toNat_of_nonneg (by omega),g.mono.le_iff_le]
    omega
  rw [countTo,e,card_range]

/-- At arbitrarily late pairs of terms, the two counting ratios
straddle the fixed interval [2/5, 9/20]. -/
theorem separate (g : Greedy rule a) (k : ℕ) :
    ∃ x y : ℕ, k < x ∧ k < y ∧ 5*countTo a x ≤ 2*x ∧ 9*y ≤ 20*countTo a y := by
  have grow (j : ℕ) : 1+4*(j:ℤ) ≤ (5:ℤ)^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.cast_succ]; omega
  obtain ⟨N,hN,hI,hX,hg⟩ := exact_jumps g (k+1)
  rw [gap,show N-2+1=N-1 by omega] at hg
  have := grow (k+1)
  refine ⟨(a (N-1)).toNat,(a (N-2)).toNat,by omega,by omega,?_,?_⟩
  · rw [atTerm g]; omega
  · rw [atTerm g]; omega


/-- The counting ratio cannot converge. This consequence uses the exact
jump endpoints alone and does not assume the density formulas. -/
theorem no_density (g : Greedy rule a) (L : ℝ) :
    ¬ Tendsto (fun x : ℕ => (countTo a x : ℝ) / x) atTop (nhds L) := by
  intro ht
  rcases lt_or_ge L (17/40 : ℝ) with h|h
  · have hup := ht.eventually (gt_mem_nhds (show L < (9/20:ℝ) by linarith))
    obtain ⟨k,hk⟩ := eventually_atTop.1 hup
    obtain ⟨_,y,_,hy,_,bound⟩ := separate g k
    have u : (countTo a y : ℝ) / y < 9/20 := hk _ hy.le
    have ypos : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    have b : (9:ℝ)*y ≤ 20*countTo a y := by exact_mod_cast bound
    have := (div_lt_iff₀ ypos).mp u
    linarith
  · have hlo := ht.eventually (lt_mem_nhds (show (2/5:ℝ) < L by linarith))
    obtain ⟨k,hk⟩ := eventually_atTop.1 hlo
    obtain ⟨x,_,hx,_,bound,_⟩ := separate g k
    have u : 2/5 < (countTo a x : ℝ) / x := hk _ hx.le
    have xpos : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have b : (5:ℝ)*countTo a x ≤ 2*x := by exact_mod_cast bound
    have := (lt_div_iff₀ xpos).mp u
    linarith
end SignedGreedy.Six
