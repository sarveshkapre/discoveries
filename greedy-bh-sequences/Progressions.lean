module

public import QuasipolynomialFromFormula
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

open Polynomial
open scoped BigOperators

namespace GreedyQuasipolynomial

/-- Refine finitely many eventual quasipolynomials to one set of progressions. -/
theorem common_progressions {ι : Type*} [Fintype ι]
    (f : ι → ℕ → ℕ) (hf : ∀ i, EventuallyQuasipolynomial (f i)) :
    ∃ m > 0, ∃ N : ℕ, ∀ r : Fin m, ∃ P : ι → Polynomial ℚ, ∀ n ≥ N, n%m = r.val →
      ∀ i, (f i n:ℚ) = (P i).eval (n:ℚ) := by
  classical
  choose q hq N hN using hf
  let m := ∏ i, q i
  let U := Finset.univ.sup N
  have hm : 0 < m := Finset.prod_pos (fun i _ => hq i)
  refine ⟨m,hm,U,?_⟩
  intro r
  let ri (i : ι) : Fin (q i) := ⟨r.val%(q i),Nat.mod_lt _ (hq i)⟩
  choose P hP using (fun i => hN i (ri i))
  refine ⟨P,?_⟩
  intro n hn hr i
  apply hP i n ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn)
  have hdiv : q i ∣ m := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  exact (Nat.mod_mod_of_dvd n hdiv).symm.trans (congrArg (fun j => j % q i) hr)

/-- If each restriction is eventually a quasipolynomial in the progression
parameter, then the whole sequence is eventually a quasipolynomial. -/
theorem quasipolynomial_of_progressions (f : ℕ → ℕ) {m : ℕ} (hm : 0 < m)
    (hf : ∀ r : Fin m, EventuallyQuasipolynomial (fun t => f (m*t+r.val))) :
    EventuallyQuasipolynomial f := by
  classical
  choose p hp N hN using hf
  let M := ∏ r, p r
  let K : ℕ := Finset.univ.sup N
  have hM : 0 < M := Finset.prod_pos (fun i _ => hp i)
  refine ⟨m*M,Nat.mul_pos hm hM,m*K,?_⟩
  intro s
  let r : Fin m := ⟨s.val%m,Nat.mod_lt _ hm⟩
  let a : Fin (p r) := ⟨(s.val/m)%p r,Nat.mod_lt _ (hp r)⟩
  obtain ⟨P,hP⟩ := hN r a
  refine ⟨P.comp ((X-C (r.val:ℚ))*C ((m:ℚ)⁻¹)),?_⟩
  intro n hn hs
  let t := n/m
  have hcut : N r ≤ t := by
    apply (Finset.le_sup (f := N) (Finset.mem_univ r)).trans
    exact (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hn)
  have hpD : p r ∣ M := Finset.dvd_prod_of_mem p (Finset.mem_univ r)
  have ha : t%p r = a.val := by
    dsimp [t,a]
    calc
      n/m%p r = n/m%M%p r := (Nat.mod_mod_of_dvd (n/m) hpD).symm
      _ = (n%(m*M))/m%p r := by rw [Nat.mod_mul_right_div_self]
      _ = _ := by rw [hs]
  have hmod : n%m = r.val :=
    (Nat.mod_mod_of_dvd n (Nat.dvd_mul_right m M)).symm.trans
      (congrArg (fun u => u%m) hs)
  have hn': m*t+r.val = n := by dsimp [t]; rw [←hmod, add_comm,Nat.mod_add_div]
  have h := hP t hcut ha
  change (f (m*t+r.val):ℚ) = P.eval (t:ℚ) at h
  rw [hn'] at h
  rw [h,eval_comp,eval_mul,eval_sub,eval_X,eval_C,eval_C]
  congr 1
  have hmq : (m:ℚ)≠0 := by exact_mod_cast hm.ne'
  have heq : (m:ℚ)*(t:ℚ)+(r.val:ℚ)=(n:ℚ) := by exact_mod_cast hn'
  field_simp
  linarith only [heq]

private theorem clear_one (P : Polynomial ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ Q : Polynomial ℤ, ∀ t : ℤ,
      ((Q.eval t:ℤ):ℚ) = (d:ℚ)*P.eval (t:ℚ) := by
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨b,hb,hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hb0 : b≠0 := nonZeroDivisors.ne_zero hb
  have hbsq : 0 < b*b := mul_self_pos.mpr hb0
  let D := (b*b).toNat
  have hD : (D:ℤ) = b*b := Int.toNat_of_nonneg hbsq.le
  refine ⟨D,by omega,C b*Q,?_⟩
  intro t
  have he := congrArg (eval (algebraMap ℤ ℚ t)) hq
  change (Q.map (algebraMap ℤ ℚ)).eval (algebraMap ℤ ℚ t) =
    (b • P).eval (algebraMap ℤ ℚ t) at he
  rw [eval_map_apply, eval_smul, zsmul_eq_mul] at he
  change ((Q.eval t:ℤ):ℚ) = (b:ℚ)*P.eval (t:ℚ) at he
  rw [eval_mul,eval_C,Int.cast_mul,he,←Int.cast_natCast,hD,Int.cast_mul]
  ring

/-- Clear the rational coefficients of finitely many polynomials with one
positive integer multiplier. -/
theorem clear_polynomial_family {ι : Type*} [Fintype ι] (P : ι → Polynomial ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ Q : ι → Polynomial ℤ, ∀ i, ∀ t : ℤ,
      (((Q i).eval t:ℤ):ℚ)=(D:ℚ)*(P i).eval (t:ℚ) := by
  classical
  choose d hd Q hQ using (fun i => clear_one (P i))
  let D := ∏ i, d i
  let e (i : ι) := ∏ j ∈ Finset.univ.erase i, d j
  refine ⟨D,Finset.prod_pos (fun i _ => hd i),fun i => C (e i:ℤ)*Q i,?_⟩
  intro i t
  have he : e i*d i=D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  rw [eval_mul,eval_C,Int.cast_mul,Int.cast_natCast,hQ i,← he,Nat.cast_mul,mul_assoc]

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.quasipolynomial_of_progressions
#print axioms GreedyQuasipolynomial.clear_polynomial_family
