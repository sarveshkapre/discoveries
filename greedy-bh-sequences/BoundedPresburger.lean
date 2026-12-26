module

public import PolynomialAtoms
public import Digits

@[expose] public section

open Set Polynomial
open scoped BigOperators

namespace GreedyQuasipolynomial
namespace BoundedPresburger

/-- One-parameter polynomial affine tests, Boolean operations, and bounded quantification. -/
inductive Formula : ℕ → Type
  | eqZero {n : ℕ} (constant : Polynomial ℤ) (weights : Fin n → Polynomial ℤ) : Formula n
  | nonneg {n : ℕ} (constant : Polynomial ℤ) (weights : Fin n → Polynomial ℤ) : Formula n
  | not {n : ℕ} : Formula n → Formula n
  | and {n : ℕ} : Formula n → Formula n → Formula n
  | ex {n m : ℕ} : Formula (m+n) → Formula n

def evalAffine {n : ℕ} (c : Polynomial ℤ) (a : Fin n → Polynomial ℤ)
    (t : ℕ) (v : Fin n → ℕ) : ℤ :=
  c.eval (t:ℤ) + ∑ j, (a j).eval (t:ℤ)*(v j:ℤ)

/-- Every quantifier ranges over naturals below t^w. -/
def Holds : {n : ℕ} → Formula n → ℕ → ℕ → (Fin n → ℕ) → Prop
  | _, .eqZero c a, t, _, v => evalAffine c a t v = 0
  | _, .nonneg c a, t, _, v => 0 ≤ evalAffine c a t v
  | _, .not A, t, w, v => ¬ Holds A t w v
  | _, .and A B, t, w, v => Holds A t w v ∧ Holds B t w v
  | _, @Formula.ex _ m A, t, w, v =>
    ∃ x : Fin m → ℕ, (∀ i, x i < t^w) ∧ Holds A t w (Fin.append x v)

abbrev DigitIndex (n w : ℕ) := Unit ⊕ (Fin n × Fin w)

abbrev parameter {n w : ℕ} (v : DigitIndex n w → ℕ) : ℕ :=
  v (.inl ())

def Domain {n w : ℕ} (v : DigitIndex n w → ℕ) : Prop :=
  2 ≤ parameter v ∧ ∀ j i, v (.inr (j,i)) < parameter v

def decode {n w : ℕ} (v : DigitIndex n w → ℕ) (j : Fin n) : ℕ :=
  digitValue (parameter v) (fun i => v (.inr (j,i)))

private theorem domain_semilinear (n w : ℕ) :
    IsSemilinearSet {v : DigitIndex n w → ℕ | Domain v} := by
  let B (j : Fin n × Fin w) : Set (DigitIndex n w → ℕ) :=
    {v | ((IntAffine.coordinate (.inr j)).shift 1).eval v ≤
      (IntAffine.coordinate (.inl ())).eval v}
  have hB (j : Fin n × Fin w) : IsSemilinearSet (B j) := IntAffine.le_semilinear _ _
  let A : Set (DigitIndex n w → ℕ) :=
    {v | (IntAffine.constant 2).eval v ≤ (IntAffine.coordinate (.inl ())).eval v}
  have hA : IsSemilinearSet A := IntAffine.le_semilinear _ _
  have h := hA.inter (IsSemilinearSet.iInter hB)
  convert h using 1
  ext v
  simp only [Domain,parameter,A,B,mem_ofPred_eq,mem_inter_iff,mem_iInter,Prod.forall,
    IntAffine.eval_shift,IntAffine.eval_coordinate,IntAffine.eval_constant,one_mul]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨by exact_mod_cast h,fun j i => by
      exact_mod_cast (Nat.succ_le_of_lt (h' j i))⟩
  · rintro ⟨h,h'⟩
    exact ⟨by exact_mod_cast h,fun j i => by have hh := h' j i; omega⟩

private theorem domain_bound {n w : ℕ} {v : DigitIndex n w → ℕ}
    (hv : Domain v) (i : DigitIndex n w) : v i ≤ parameter v := by
  cases i with
  | inl u => cases u; exact le_rfl
  | inr j => exact (hv.2 j.1 j.2).le

noncomputable def expanded {n w : ℕ} (a : Fin n → Polynomial ℤ) :
    DigitIndex n w → Polynomial ℤ
  | .inl _ => 0
  | .inr (j,i) => a j * X^i.val

private theorem expanded_eval {n w : ℕ} (c : Polynomial ℤ) (a : Fin n → Polynomial ℤ)
    (v : DigitIndex n w → ℕ) :
    polynomialAffine (.inl ()) c (expanded a) v = evalAffine c a (parameter v) (decode v) := by
  unfold polynomialAffine evalAffine parameter decode digitValue
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [expanded, eval_zero, zero_mul, Finset.sum_const_zero, zero_add, eval_mul,
    eval_pow, eval_X, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [parameter]
  ring


def keepIndex {n m w : ℕ} : DigitIndex n w → DigitIndex (m+n) w
  | .inl u => .inl u
  | .inr (j,i) => .inr (j.natAdd m,i)

def keepDigits {n m w : ℕ} : (DigitIndex (m+n) w → ℕ) →+ (DigitIndex n w → ℕ) :=
  { toFun := fun v i => v (keepIndex i)
    map_zero' := rfl
    map_add' := by intros; rfl }

private theorem keep_parameter {n m w : ℕ} (v : DigitIndex (m+n) w → ℕ) :
    parameter (keepDigits v : DigitIndex n w → ℕ) = parameter v := rfl

private theorem keep_domain {n m w : ℕ} {v : DigitIndex (m+n) w → ℕ} (hv : Domain v) :
    Domain (keepDigits v : DigitIndex n w → ℕ) :=
  ⟨hv.1, fun j i => hv.2 (j.natAdd m) i⟩

private theorem decode_append_keep {n m w : ℕ} (v : DigitIndex (m+n) w → ℕ) :
    Fin.append (fun j : Fin m => decode v (j.castAdd n))
      (decode (keepDigits v : DigitIndex n w → ℕ)) = decode v := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
  · rw [Fin.append_right]
    rfl

private theorem semantics_ex_semilinear {n m w : ℕ} (p : ℕ → (Fin (m+n) → ℕ) → Prop)
    (hp : IsSemilinearSet {v : DigitIndex (m+n) w → ℕ | Domain v ∧ p (parameter v) (decode v)}) :
    IsSemilinearSet {v : DigitIndex n w → ℕ | Domain v ∧
      ∃ x : Fin m → ℕ, (∀ i, x i < (parameter v)^w) ∧
        p (parameter v) (Fin.append x (decode v))} := by
  classical
  have h := hp.image (keepDigits (n := n) (m := m) (w := w))
  convert h using 1
  ext v
  constructor
  · rintro ⟨hv,x,hx,hp'⟩
    have he (j : Fin m) := exists_digits
      (show 0 < parameter v by have := hv.1; omega) (hx j)
    choose d hd hdx using he
    let v' : DigitIndex (m+n) w → ℕ :=
      Sum.elim (fun _ => parameter v) (fun ji =>
        Fin.append (fun j => d j ji.2) (fun j => v (.inr (j,ji.2))) ji.1)
    have ht : parameter v' = parameter v := rfl
    have hk : keepDigits (n := n) (m := m) (w := w) v' = v := by
      funext z
      cases z with
      | inl u => cases u; rfl
      | inr j =>
        rcases j with ⟨j,i⟩
        simp [keepDigits, keepIndex, v']
    have h0 : (fun j : Fin m => decode v' (j.castAdd n)) = x := by
      funext j
      have hd' : (fun i => v' (.inr (j.castAdd n,i))) = d j := by
        funext i
        change Fin.append _ _ (j.castAdd n) = d j i
        rw [Fin.append_left]
      unfold decode
      rw [ht,hd',hdx]
    refine ⟨v',⟨⟨hv.1,?_⟩,?_⟩,hk⟩
    · intro j i
      refine Fin.addCases (fun u => ?_) (fun u => ?_) j
      · simpa [v'] using hd u i
      · simpa [v'] using hv.2 u i
    · rw [← decode_append_keep v',hk,ht,h0]
      exact hp'
  · rintro ⟨v',⟨hD,hP⟩,rfl⟩
    refine ⟨keep_domain hD,fun j => decode v' (j.castAdd n), ?_, ?_⟩
    · intro j
      exact digitValue_lt_pow (show 0 < parameter v' by have := hD.1; omega)
        _ (fun i => hD.2 (j.castAdd n) i)
    · rw [decode_append_keep,keep_parameter]
      exact hP

/-- Polynomial-affine arithmetic with bounded quantifiers is ordinary semilinear arithmetic
when all free variables are represented by their uniformly bounded digits. -/
theorem holds_semilinear {n : ℕ} (F : Formula n) (w : ℕ) :
    IsSemilinearSet {v : DigitIndex n w → ℕ | Domain v ∧ Holds F (parameter v) w (decode v)} := by
  induction F with
  | @eqZero n c a =>
    simp only [Holds, ← expanded_eval]
    exact (polynomialAffine_atom_semilinear (.inl () : DigitIndex n w) c (expanded a)
      (domain_semilinear n w) (fun _ h => h.1) (fun _ h => domain_bound h)).1
  | @nonneg n c a =>
    simp only [Holds, ← expanded_eval]
    exact (polynomialAffine_atom_semilinear (.inl () : DigitIndex n w) c (expanded a)
      (domain_semilinear n w) (fun _ h => h.1) (fun _ h => domain_bound h)).2
  | @not n A ih =>
    have h := (domain_semilinear n w).inter ih.compl
    convert h using 1
    ext v
    simp only [Holds,mem_inter_iff,mem_compl_iff,mem_ofPred_eq]
    tauto
  | @and n A B ihA ihB =>
    have h := ihA.inter ihB
    convert h using 1
    ext v
    simp only [Holds,mem_inter_iff,mem_ofPred_eq]
    tauto
  | @ex n m A ih =>
    exact semantics_ex_semilinear (fun t v => Holds A t w v) ih

end BoundedPresburger
end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.BoundedPresburger.holds_semilinear
