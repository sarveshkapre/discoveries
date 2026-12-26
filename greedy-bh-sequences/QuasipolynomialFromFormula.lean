module

public import BoundedPresburger
public import SemilinearFunction

@[expose] public section

open Set Polynomial
open scoped BigOperators

namespace GreedyQuasipolynomial

/-- The constituent polynomials are evaluated at the argument itself. -/
def EventuallyQuasipolynomial (f : ℕ → ℕ) : Prop :=
  ∃ m > 0, ∃ N : ℕ, ∀ r : Fin m, ∃ P : Polynomial ℚ, ∀ n ≥ N,
    n%m = r.val → (f n : ℚ)=P.eval (n:ℚ)

private theorem recombine_quasiAffine {w N : ℕ} (f : ℕ → ℕ) (d : ℕ → Fin w → ℕ)
    (hd : EventuallyQuasiAffine d)
    (hv : ∀ t ≥ N, digitValue t (d t)=f t) :
    EventuallyQuasipolynomial f := by
  obtain ⟨m,hm,N0,h⟩ := hd
  refine ⟨m,hm,max N (m*N0),?_⟩
  intro r
  obtain ⟨a,b,hab⟩ := h r
  refine ⟨∑ i, (C (a i)*X+C (b i))*X^i.val,?_⟩
  intro n hn hr
  have hN0 : N0 ≤ n/m :=
    (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using (le_max_right N (m*N0)).trans hn)
  have hsplit : m*(n/m)+r.val=n := by
    rw [← hr,add_comm,Nat.mod_add_div]
  have hcoef := hab (n/m) hN0
  rw [hsplit] at hcoef
  have hn0 : N ≤ n := (le_max_left _ _).trans hn
  rw [← hv n hn0]
  simp only [digitValue, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Polynomial.eval_finsetSum,
    eval_mul, eval_add, eval_C, eval_X, eval_pow]
  exact Finset.sum_congr rfl (fun i _ => by rw [hcoef i])

open BoundedPresburger

/-- A bounded formula with exactly one possible value for large parameters defines
an eventual quasipolynomial. The proof uses finitely many ordinary semilinear digits. -/
theorem quasipolynomial_of_singleton_formula (f : ℕ → ℕ) (F : Formula 1) (w N : ℕ)
    (hbound : ∀ t ≥ N, 2 ≤ t ∧ f t < t^w)
    (hvalue : ∀ t ≥ N, ∀ x < t^w, Holds F t w (fun _ => x) ↔ x=f t) :
    EventuallyQuasipolynomial f := by
  classical
  have hd (t : ℕ) (ht : N ≤ t) : ∃ d : Fin w → ℕ, (∀ i, d i < t) ∧ digitValue t d=f t :=
    exists_digits (show 0 < t by have := (hbound t ht).1; omega) (hbound t ht).2
  let d (t : ℕ) : Fin w → ℕ := if ht : N ≤ t then (hd t ht).choose else fun _ => 0
  have hD (t : ℕ) (ht : N ≤ t) : (∀ i, d t i < t) ∧ digitValue t (d t)=f t := by
    simpa only [d,dif_pos ht] using (hd t ht).choose_spec
  let Q : Set (DigitIndex 1 w → ℕ) := {v | N ≤ parameter v}
  have hQ : IsSemilinearSet Q := by
    have h := IntAffine.le_semilinear (IntAffine.constant N)
      (IntAffine.coordinate (Sum.inl () : DigitIndex 1 w))
    convert h using 1
    ext v
    simp [Q,parameter]
  let input : Set (DigitIndex 1 w → ℕ) :=
    Q ∩ {v | Domain v ∧ Holds F (parameter v) w (decode v)}
  let digitsOut : (DigitIndex 1 w → ℕ) →+ (ℕ × (Fin w → ℕ)) :=
    { toFun := fun v => (parameter v,fun i => v (.inr (0,i)))
      map_zero' := rfl
      map_add' := by intros; rfl }
  let G := digitsOut '' input
  have hG : IsSemilinearSet G := (hQ.inter (holds_semilinear F w)).image digitsOut
  have hfun : ∀ z ∈ G, z.2 = d z.1 := by
    rintro _ ⟨v,⟨hN,hv,hF⟩,rfl⟩
    change N ≤ parameter v at hN
    change (fun i => v (.inr (0,i))) = d (parameter v)
    have hp : 0 < parameter v := by have := hv.1; omega
    apply digitValue_injective hp (fun i => hv.2 0 i) (hD _ hN).1
    change decode v 0 = digitValue (parameter v) (d (parameter v))
    rw [(hD _ hN).2]
    apply (hvalue (parameter v) hN (decode v 0) (digitValue_lt_pow hp _ (hv.2 0))).mp
    have heq : (fun _ : Fin 1 => decode v 0) = decode v := by
      funext j
      rw [Fin.fin_one_eq_zero j]
    rwa [heq]
  have hdom : ∃ N₁ : ℕ, ∀ t ≥ N₁, (t,d t) ∈ G := by
    refine ⟨N,?_⟩
    intro t ht
    let v : DigitIndex 1 w → ℕ := Sum.elim (fun _ => t) (fun j => d t j.2)
    have hparam : parameter v=t := rfl
    have hv : Domain v := ⟨(hbound t ht).1,fun _ i => (hD t ht).1 i⟩
    have hdecode : decode v=(fun _ => f t) := by
      funext i
      exact (hD t ht).2
    refine ⟨v,⟨ht,hv,?_⟩,rfl⟩
    rw [hparam,hdecode]
    exact (hvalue t ht (f t) (hbound t ht).2).mpr rfl
  exact recombine_quasiAffine f d (semilinear_function_eventually_quasiAffine d hG hfun hdom)
    (fun t ht => (hD t ht).2)

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.quasipolynomial_of_singleton_formula
