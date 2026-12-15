import Relabel
import PrimeSquare

namespace FactorPoset.Filter.CubeEncoding
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

variable {p i j k l : ℕ}
def code (a b m : ℕ) := a^(m.factorization 2) * b^(m.factorization 3)

lemma code_mul (a b : ℕ) : MultiplicativeOnPos (code a b) := by
  intro u v hu hv
  simp only [code,Nat.factorization_mul hu.ne' hv.ne', Finsupp.add_apply,pow_add]
  ring

lemma code_eq (a b i j : ℕ) : code a b (2^i * 3^j) = a^i * b^j := by
  rw [code_mul a b _ _ (by positivity) (by positivity)]
  simp [code,Nat.factorization_pow,Nat.prime_two.factorization,Nat.prime_three.factorization]

lemma exponent_le (ha : 1 < a) (nd : ¬ a ∣ b^3) (hl : l ≤ 3)
    (e : a^i*b^j = a^k*b^l) : i ≤ k := by
  by_contra! h
  have div : a^(k+1) ∣ a^k*b^l := e ▸ (pow_dvd_pow a h).trans (dvd_mul_right _ _)
  rw [pow_succ,Nat.mul_dvd_mul_iff_left (pow_pos (by omega) _)] at div
  exact nd (div.trans (pow_dvd_pow _ hl))

lemma faithful (ha : 1<a) (hb : 1<b) (nd : ¬ a ∣ b^3) :
    Set.InjOn (code a b) {m | m ∣ 2^2*3^3} := by
  intro u hu v hv eq
  obtain ⟨u1,u2,hu1,hu2,rfl⟩ := Nat.dvd_mul.mp hu
  obtain ⟨v1,v2,hv1,hv2,rfl⟩ := Nat.dvd_mul.mp hv
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu1
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hu2
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv1
  obtain ⟨l,hl,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv2
  rw [code_eq,code_eq] at eq
  have ik := le_antisymm (exponent_le ha nd hl eq) (exponent_le ha nd hj eq.symm)
  subst k
  have jl : j = l := Nat.pow_right_injective hb (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) eq)
  rw [jl]

lemma pure {n : ℕ} (ha : 1<a) : Set.InjOn (code a 1) {m | m ∣ 2^n} := by
  intro u hu v hv eq
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
  have id (k : ℕ) : code a 1 (2^k) = a^k := by simpa using code_eq a 1 k 0
  rw [id,id] at eq
  rw [Nat.pow_right_injective ha eq]

end
end FactorPoset.Filter.CubeEncoding
