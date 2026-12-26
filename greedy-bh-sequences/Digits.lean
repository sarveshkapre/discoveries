module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace GreedyQuasipolynomial

/-- Evaluate a fixed-width tuple of base-t digits, with the units digit first. -/
def digitValue {w : ℕ} (t : ℕ) (digits : Fin w → ℕ) : ℕ :=
  ∑ i, digits i*t^i.val

@[simp] theorem digitValue_zero (t : ℕ) (digits : Fin 0 → ℕ) :
    digitValue t digits = 0 := by simp [digitValue]

theorem digitValue_succ {w : ℕ} (t : ℕ) (digits : Fin (w+1) → ℕ) :
    digitValue t digits = digits 0 + t*digitValue t (fun i => digits i.succ) := by
  unfold digitValue
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem digitValue_lt_pow {w t : ℕ} (ht : 0 < t) (digits : Fin w → ℕ)
    (hb : ∀ i, digits i < t) : digitValue t digits < t^w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [digitValue_succ, pow_succ']
    have hr := ih (fun i => digits i.succ) (fun i => hb i.succ)
    have hmul := Nat.mul_le_mul_left t (show digitValue t (fun i => digits i.succ)+1 ≤ t^w by omega)
    rw [Nat.mul_add,mul_one] at hmul
    have h0 := hb 0
    omega

theorem exists_digits {w t x : ℕ} (ht : 0 < t) (hx : x < t^w) :
    ∃ d : Fin w → ℕ, (∀ i, d i < t) ∧ digitValue t d = x := by
  induction w generalizing x with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp_all⟩
  | succ w ih =>
    have hq : x/t < t^w :=
      (Nat.div_lt_iff_lt_mul ht).mpr (by simpa [pow_succ] using hx)
    obtain ⟨r,hr,hrx⟩ := ih hq
    refine ⟨Fin.cons (x%t) r, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using Nat.mod_lt x ht
      · simpa using hr j
    · rw [digitValue_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hrx, Nat.mod_add_div]

theorem digitValue_injective {w t : ℕ} (ht : 0 < t) {a b : Fin w → ℕ}
    (ha : ∀ i, a i < t) (hb : ∀ i, b i < t)
    (he : digitValue t a = digitValue t b) : a = b := by
  induction w with
  | zero => ext i; exact Fin.elim0 i
  | succ w ih =>
    rw [digitValue_succ, digitValue_succ] at he
    have hmod := congrArg (fun n : ℕ => n%t) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
    have he' : t*digitValue t (fun i => a i.succ) = t*digitValue t (fun i => b i.succ) := by
      rw [hmod] at he
      omega
    have ht' := Nat.eq_of_mul_eq_mul_left ht he'
    have hr := ih (fun i => ha i.succ) (fun i => hb i.succ) ht'
    funext i
    refine Fin.cases hmod (fun j => congr_fun hr j) i

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.exists_digits
#print axioms GreedyQuasipolynomial.digitValue_injective
