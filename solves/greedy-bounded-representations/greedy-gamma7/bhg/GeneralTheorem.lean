import BoundedStep
import Progressions

open Polynomial
open scoped BigOperators

open GreedyQuasipolynomial
namespace BoundedGreedy

private theorem progression_models {k m N G : ℕ} (hG : 1 ≤ G) (hm : 0 < m) (r : Fin m)
    (P : Fin (k+1) → Polynomial ℚ)
    (hP : ∀ h ≥ N, h%m=r.val → ∀ i, (gamma G h i.val:ℚ)=(P i).eval (h:ℚ)) :
    ∃ d : StepPolynomials k, ∃ T ≥ 2, ∀ t ≥ T,
      Model G d t (m*t+r.val) ∧ 1 ≤ m*t+r.val ∧
        m*t+r.val < t^(k+2) ∧ gamma G (m*t+r.val) (k+1) < t^(k+2) := by
  let affine : Polynomial ℚ := C (m:ℚ)*X+C (r.val:ℚ)
  obtain ⟨D,hD,Q,hQ⟩ := clear_polynomial_family (fun i => (P i).comp affine)
  let d : StepPolynomials k :=
    { h := C (m:ℤ)*X+C (r.val:ℤ)
      scale := D
      weights := fun i => Q ⟨k-i.val,by omega⟩
      last := Q (Fin.last k) }
  let A := m+r.val+1
  let T := N+A+A^k+2
  refine ⟨d,T,by dsimp [T]; omega,?_⟩
  intro t ht
  let h := m*t+r.val
  have ht1 : 1 ≤ t := by dsimp [T] at ht; omega
  have htA : A < t := by dsimp [T] at ht; omega
  have htAk : A^k < t := by dsimp [T] at ht; omega
  have h_t : t ≤ h := by
    have hmt : t ≤ m*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ m from hm)
    dsimp [h]
    omega
  have hN : N ≤ h := (by dsimp [T] at ht; omega : N ≤ t).trans h_t
  have hmod : h%m=r.val := by
    dsimp [h]
    rw [Nat.mul_comm m t]
    simp [Nat.mod_eq_of_lt r.isLt]
  have hqm (i : Fin (k+1)) : (Q i).eval (t:ℤ) = (D:ℤ)*(gamma G h i.val:ℤ) := by
    have hs : (((Q i).eval (t:ℤ):ℤ):ℚ) = (D:ℚ)*(gamma G h i.val:ℚ) := calc
      _ = (D:ℚ)*((P i).comp affine).eval ((t:ℤ):ℚ) := hQ i (t:ℤ)
      _ = (D:ℚ)*(P i).eval (h:ℚ) := by
        simp [affine, h, eval_comp, Nat.cast_add, Nat.cast_mul]
      _ = _ := by rw [← hP h hN hmod i]
    exact_mod_cast hs
  have hd : Model G d t h := by
    refine ⟨hD,?_,?_,?_⟩
    · simp [d,h]
    · intro i
      rw [prefix_entry hG (show 1 ≤ h from ht1.trans h_t)]
      exact hqm ⟨k-i.val,by omega⟩
    · exact hqm (Fin.last k)
  have hh : 1 ≤ h := ht1.trans h_t
  have hA : h+1 ≤ A*t := by
    have hx : r.val+1 ≤ (r.val+1)*t := by simpa using Nat.mul_le_mul_left (r.val+1) ht1
    have he : A = m+(r.val+1) := by dsimp [A]; omega
    rw [he,Nat.add_mul]
    dsimp [h]
    omega
  have hlt : h < t^2 := calc
    _ < A*t := by omega
    _ < t*t := Nat.mul_lt_mul_of_pos_right htA ht1
    _ = _ := by ring
  have hg : gamma G h (k+1) < t^(k+1) := calc
    _ ≤ (h+1)^k := gamma_upper hG hh k
    _ ≤ (A*t)^k := Nat.pow_le_pow_left hA k
    _ = A^k*t^k := by rw [mul_pow]
    _ < t*t^k := Nat.mul_lt_mul_of_pos_right htAk (Nat.pow_pos ht1)
    _ = _ := by rw [pow_succ']
  exact ⟨hd,hh,hlt.trans_le (Nat.pow_le_pow_right ht1 (by omega)),
    hg.trans_le (Nat.pow_le_pow_right ht1 (by omega))⟩

/-- Every fixed position in the greedy B_h[G] sequence is eventually a quasipolynomial in h. -/
theorem eqp {G : ℕ} (hG : 1 ≤ G) (k : ℕ) :
    EventuallyQuasipolynomial (fun h => gamma G h k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      refine ⟨1,by decide,0,fun _ => ⟨0,?_⟩⟩
      intro n _ _
      simp
    | succ k =>
      have hprev (i : Fin (k+1)) : EventuallyQuasipolynomial (fun h => gamma G h i.val) :=
        ih i.val i.isLt
      obtain ⟨m,hm,N,hP⟩ := common_progressions (fun (i : Fin (k+1)) h => gamma G h i.val) hprev
      apply quasipolynomial_of_progressions _ hm
      intro r
      obtain ⟨P,hPr⟩ := hP r
      obtain ⟨d,T,hT,h⟩ := progression_models hG hm r P hPr
      exact eqp_next hG k d m r.val (k+2) T hT h

end BoundedGreedy

#print axioms BoundedGreedy.eqp
