import Rank
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.GaloisField

/-! An integer eigenfunction of a translation sum stays an eigenfunction
when all shifts are scaled by a unit of the prime field. We use the group
algebra modulo large primes, then lift a unit to an integer with no small
prime divisor. No diagonalization of scalar quadratic forms is needed. -/

namespace WeakPrivacy.Square
open Finset AddMonoidAlgebra
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] {l : ℕ} [Fact l.Prime]

/-- Integer eigenfunction relation before division by the alphabet size. -/
def Eigen (H : G → G) (g : G → ℤ) (r : ℤ) := ∀ u, ∑ x, g (u + H x) = r * g u

private lemma modular (H : G → G) (g : G → ℤ) (r : ℤ) (he : Eigen H g r) (u : G) :
    ((∑ x, g (u + l • H x)) : ℤ) ≡ r * g u [ZMOD l] := by
  let v : AddMonoidAlgebra (ZMod l) G := ∑ y, single y (g y : ZMod l)
  let A (J : G → G) : AddMonoidAlgebra (ZMod l) G := ∑ x, single (-J x) 1
  have cv (a : ZMod l) (z : G) : (single 0 a * v).coeff z = a * g z := by
    simp [v, mul_sum, single_mul_single, coeff_sum, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
  have act (J : G → G) (z : G) : (A J * v).coeff z = ∑ x, (g (z + J x) : ZMod l) := by
    unfold A v
    rw [sum_mul]
    simp only [mul_sum, single_mul_single, one_mul, coeff_sum,
      Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
    refine sum_congr rfl fun x _ => ?_
    simp [neg_add_eq_iff_eq_add, add_comm (J x)]
  have hv : A H * v = single 0 (r : ZMod l) * v := by
    apply AddMonoidAlgebra.ext
    ext z
    rw [act, cv, ← Int.cast_sum, he, Int.cast_mul]
  have power (n : ℕ) : A H ^ n * v = (single 0 (r : ZMod l)) ^ n * v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hv, mul_left_comm, ih, pow_succ', mul_assoc]
  have hp := power l
  have ha : A H ^ l = A (fun x => l • H x) := by
    unfold A
    have : CharP (AddMonoidAlgebra (ZMod l) G) l :=
      charP_of_injective_algebraMap (algebraMap (ZMod l) (AddMonoidAlgebra (ZMod l) G)).injective l
    rw [sum_pow_char l]
    simp [single_pow]
  rw [ha, single_pow, smul_zero, ZMod.pow_card] at hp
  have eq := congrArg (fun a : AddMonoidAlgebra (ZMod l) G => a.coeff u) hp
  rw [act, cv, ← Int.cast_sum, ← Int.cast_mul] at eq
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp eq


/-- A nonzero residue represented by a positive integer with no prime
factor below the chosen cutoff. -/
private lemma rough {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (B : ℕ) :
    ∃ n : ℕ, (n : ZMod p) = c ∧ ∀ l : ℕ, l.Prime → l ∣ n → B < l := by
  let S := (range (B+1)).filter (fun x : ℕ => (x : ZMod p) ≠ 0)
  let m := ∏ x ∈ S, x
  have hm : (m : ZMod p) ≠ 0 := by
    unfold m
    rw [Nat.cast_prod]
    exact prod_ne_zero_iff.mpr fun _ hx => (mem_filter.mp hx).2
  let t := ((c-1)/(m : ZMod p)).val
  have he : ((1+m*t : ℕ) : ZMod p) = c := by
    simp only [t,Nat.cast_add,Nat.cast_one,Nat.cast_mul,ZMod.natCast_zmod_val]
    field_simp
    ring
  refine ⟨1+m*t,he,?_⟩
  intro l hl hd
  by_contra! h
  have hn : (l : ZMod p) ≠ 0 := by
    intro hz
    obtain ⟨b,hb⟩ := hd
    rw [hb,Nat.cast_mul,hz,zero_mul] at he
    exact hc he.symm
  have hm' : l ∣ m := dvd_prod_of_mem (fun x => x)
    (show l ∈ S from mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩)
  have h₁ : l ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hm' t)).mpr hd
  exact hl.ne_one (Nat.dvd_one.mp h₁)

/-- Rational translation eigenfunctions are stable under prime-field scaling.
For integer weights, reduction modulo sufficiently large primes loses no equality. -/
theorem Eigen.scale {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
    {H : G → G} {g : G → ℤ} {r : ℤ} (he : Eigen H g r)
    (c : ZMod p) (hc : c ≠ 0) : Eigen (fun x => c • H x) g r := by
  let err (J : G → G) (u : G) := (r * g u - ∑ x, g (u + J x)).natAbs
  let B := ∑ J : G → G, ∑ u, err J u
  have bound (J : G → G) (u : G) : err J u ≤ B :=
    (single_le_sum (f := err J) (fun i _ => Nat.zero_le _) (mem_univ u)).trans
      (single_le_sum (f := fun j => ∑ i, err j i) (fun _ _ => Nat.zero_le _) (mem_univ J))
  obtain ⟨n,hn,hn'⟩ := rough c hc B
  have step (a : ℕ) (ha : a ≠ 0) (hs : ∀ l : ℕ, l.Prime → l ∣ a → B < l)
      (J : G → G) (hj : Eigen J g r) : Eigen (fun x => a • J x) g r := by
    induction a using Nat.recOnMul generalizing J with
    | zero => contradiction
    | one => simpa using hj
    | prime l hl =>
      have : Fact l.Prime := ⟨hl⟩
      intro u
      by_contra hne
      have hd := Int.natAbs_dvd_natAbs.mpr (modular (l := l) J g r hj u).dvd
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))) hd
      have he' : l ≤ B := hle.trans (bound (fun x => l • J x) u)
      exact (hs l hl dvd_rfl).not_ge he'
    | mul a b ia ib =>
      have h₁ := ib (right_ne_zero_of_mul ha)
        (fun l hl hd => hs l hl (dvd_mul_of_dvd_right hd _)) J hj
      simp only [mul_smul]
      exact ia (left_ne_zero_of_mul ha)
        (fun l hl hd => hs l hl (dvd_mul_of_dvd_left hd _)) _ h₁
  rw [← hn]
  simp only [Nat.cast_smul_eq_nsmul]
  exact step n (by rintro rfl; simp [hc.symm] at hn) hn' H he

end WeakPrivacy.Square
