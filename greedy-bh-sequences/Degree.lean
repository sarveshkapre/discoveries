module

public import GreedyQuasipolynomial
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

open Filter Polynomial
open scoped Topology

namespace GreedyQuasipolynomial

private theorem greedy_upper_homogeneous {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    g h (k+1) ≤ 2^k*h^k := by
  refine (g_upper hh k).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

private theorem constituent_degree {m N k : ℕ} (hm : 0 < m) (r : Fin m)
    (P : Polynomial ℚ)
    (hP : ∀ n ≥ N, n%m=r.val → (g n (k+1):ℚ)=P.eval (n:ℚ)) :
    P.natDegree=k := by
  let n (t : ℕ) := m*t+r.val
  let A : ℚ := (2*(k+1)^(k+1) : ℕ)
  let B : ℚ := (2:ℚ)^k
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hpath (t : ℕ) : t ≤ n t := by
    have h : t ≤ m*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ m from hm)
    dsimp [n]
    omega
  have hd : Tendsto (fun t => (n t:ℚ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono hpath (tendsto_id : Tendsto id atTop atTop))
  have hdata : ∀ᶠ t : ℕ in atTop,
      0 < (n t:ℚ) ∧ 0 < P.eval (n t:ℚ) ∧
      (n t:ℚ)^k ≤ A*P.eval (n t:ℚ) ∧ P.eval (n t:ℚ) ≤ B*(n t:ℚ)^k := by
    apply Filter.eventually_atTop.2
    refine ⟨max N 1,?_⟩
    intro t ht
    have h1 : 1 ≤ n t := ((le_max_right N 1).trans ht).trans (hpath t)
    have hN : N ≤ n t := ((le_max_left N 1).trans ht).trans (hpath t)
    have hr : n t%m=r.val := by
      dsimp [n]
      rw [Nat.mul_comm m t]
      simp [Nat.mod_eq_of_lt r.isLt]
    have he := hP (n t) hN hr
    rw [← he]
    have hg : 0 < g (n t) (k+1) := (g_succ_admissible h1 k).1
    refine ⟨by exact_mod_cast h1,by exact_mod_cast hg,?_,?_⟩
    · dsimp [A]
      exact_mod_cast g_lower h1 k
    · dsimp [B]
      exact_mod_cast greedy_upper_homogeneous h1 k
  let Xk : Polynomial ℚ := X^k
  have heq : P.degree=Xk.degree := by
    apply le_antisymm
    · apply le_of_not_gt
      intro hless
      have hlim := (div_tendsto_atTop_zero_of_degree_lt hless).comp hd
      have hle : ∀ᶠ t : ℕ in atTop, 1/B ≤ Xk.eval (n t:ℚ)/P.eval (n t:ℚ) := by
        filter_upwards [hdata] with t ht
        apply (div_le_div_iff₀ hB ht.2.1).mpr
        simpa [Xk,mul_comm] using ht.2.2.2
      exact (not_le_of_gt (one_div_pos.mpr hB)) (ge_of_tendsto hlim hle)
    · apply le_of_not_gt
      intro hless
      have hlim := (div_tendsto_atTop_zero_of_degree_lt hless).comp hd
      have hle : ∀ᶠ t : ℕ in atTop, 1/A ≤ P.eval (n t:ℚ)/Xk.eval (n t:ℚ) := by
        filter_upwards [hdata] with t ht
        have hX : 0 < Xk.eval (n t:ℚ) := by simpa [Xk] using pow_pos ht.1 k
        apply (div_le_div_iff₀ hA hX).mpr
        simpa [Xk,mul_comm] using ht.2.2.1
      exact (not_le_of_gt (one_div_pos.mpr hA)) (ge_of_tendsto hlim hle)
  exact natDegree_eq_of_degree_eq_some (by simpa [Xk,degree_X_pow] using heq)

/-- The (k+1)st positive greedy term is eventually quasipolynomial of
degree exactly k on every constituent. The definition uses the literal greedy list. -/
theorem greedy_terms_exact_degree (k : ℕ) :
    ∃ m > 0, ∃ N : ℕ, ∀ r : Fin m, ∃ P : Polynomial ℚ, P.natDegree=k ∧
      ∀ n ≥ N, n%m=r.val → ((A369818.greedy n (k+2)).getLastD 0:ℚ)=P.eval (n:ℚ) := by
  obtain ⟨m,hm,N,h⟩ := every_greedy_term_eventually_quasipolynomial (k+1)
  refine ⟨m,hm,N,?_⟩
  intro r
  obtain ⟨P,hP⟩ := h r
  refine ⟨P,constituent_degree hm r P hP,?_⟩
  simpa only [greedy_getLastD_eq] using hP

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.greedy_terms_exact_degree
