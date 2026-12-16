import PrimeLocal

/-!
The valuation estimate for a chain of alternating runs and ordinary vertices.
The hypotheses isolate the single-vertex factorial calculation and the
order-three binomial transform. The chain length and entries are arbitrary.
-/

namespace PathBlock

open DeBruijnTernary.PrimeLocal

variable {p : ℕ} [Fact p.Prime]

/-- A bound allowing a digit balance on the two sides. -/
def Pays (p charge credit : ℕ) (x : ℚ) : Prop :=
  ∃ t : ℕ, charge ≤ p * t + credit ∧ valGE p (t : ℤ) x

theorem pays_sum {ι : Type*} {a b : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i, Pays p a b (f i)) :
    Pays p a b (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    have hp := Fact.out (p := p.Prime)
    refine ⟨a, ?_, by simpa using valGE_zero p (a : ℤ)⟩
    exact le_trans (Nat.le_mul_of_pos_left _ hp.pos) (Nat.le_add_right _ _)
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    obtain ⟨u, hu, fu⟩ := h i
    obtain ⟨v, hv, fv⟩ := ih
    rcases le_total u v with h' | h'
    · exact ⟨u, hu, valGE_add fu (valGE_mono (by exact_mod_cast h') fv)⟩
    · exact ⟨v, hv, valGE_add (valGE_mono (by exact_mod_cast h') fu) fv⟩

abbrev Kernel (p : ℕ) := Fin p → Fin p → ℚ

def compose (A B : Kernel p) : Kernel p :=
  fun u v => ∑ w, A u w * B w v

/-- A run followed by an ordinary vertex.
A singular run costs one unit if the two digits add to less than p-1.
The ordinary vertex pays for the sum of its digits in units of p. -/
structure Step (p : ℕ) where
  run : Kernel p
  ordinary : Kernel p
  singular : ℕ
  small : singular ≤ 1
  integral : ∀ u v, valGE p 0 (run u v)
  below : singular = 1 → ∀ u v, u.val + v.val < p - 1 → valGE p 1 (run u v)
  carry : ∀ u v, Pays p (u.val + v.val) 0 (ordinary u v)

theorem step_bound (S : Step p) (u v : Fin p) :
    Pays p (S.singular * (p - 1) + v.val) u.val (compose S.run S.ordinary u v) := by
  apply pays_sum
  intro w
  obtain ⟨t, ht, hv⟩ := S.carry w v
  have h := S.small
  by_cases h1 : S.singular = 1
  · rw [h1, one_mul]
    by_cases h2 : u.val + w.val < p - 1
    · refine ⟨1+t, ?_, ?_⟩
      · rw [Nat.mul_add, Nat.mul_one]
        omega
      · simpa using valGE_mul (S.below h1 u w h2) hv
    · exact ⟨t, by omega, by simpa using valGE_mul (S.integral u w) hv⟩
  · rw [show S.singular = 0 by omega, zero_mul]
    exact ⟨t, by omega, by simpa using valGE_mul (S.integral u w) hv⟩

def total : List (Step p) → ℕ
  | [] => 0
  | S :: xs => S.singular + total xs

def transfer : List (Step p) → Kernel p
  | [] => fun u v => if u = v then 1 else 0
  | S :: xs => compose (compose S.run S.ordinary) (transfer xs)

theorem path_bound (xs : List (Step p)) (u v : Fin p) :
    Pays p (total xs * (p - 1) + v.val) u.val (transfer xs u v) := by
  induction xs generalizing u with
  | nil =>
    simp only [transfer, total, zero_mul, zero_add]
    split
    · next h =>
      subst v
      exact ⟨0, by simp, by simp [valGE]⟩
    · exact ⟨1, by rw [Nat.mul_one]; have := v.isLt; omega, valGE_zero _ _⟩
  | cons S xs ih =>
    rw [transfer, total, Nat.add_mul]
    apply pays_sum
    intro w
    obtain ⟨a, ha, h₁⟩ := step_bound S u w
    obtain ⟨b, hb, h₂⟩ := ih w
    exact ⟨a+b, by rw [Nat.mul_add]; omega, by simpa using valGE_mul h₁ h₂⟩

/-- For zero endpoints (or equal digits) there is a loss of at most
one power of p per p singular runs. -/
theorem singular_bound (xs : List (Step p)) (u : Fin p) :
    valGE p ((total xs - total xs / p : ℕ) : ℤ) (transfer xs u u) := by
  obtain ⟨t, ht, hv⟩ := path_bound xs u u
  have hp := (Fact.out (p := p.Prime)).pos
  apply valGE_mono _ hv
  suffices total xs - total xs / p ≤ t by exact_mod_cast this
  have he : total xs * p = total xs * (p - 1) + total xs := by
    rw [← Nat.mul_succ, show (p - 1).succ = p by omega]
  have hw : total xs - t ≤ total xs / p := by
    apply (Nat.le_div_iff_mul_le hp).2
    rw [Nat.sub_mul, Nat.mul_comm t p]
    omega
  omega

/-- An ordinary vertex before a cluster pays for the initially free digit.
The resulting estimate holds for *every* pair of outside digits. -/
theorem cluster_bound (A : Kernel p)
    (ha : ∀ i j, Pays p (i.val + j.val) 0 (A i j))
    (xs : List (Step p)) (u v : Fin p) :
    valGE p ((total xs - total xs / p : ℕ) : ℤ)
      (compose A (transfer xs) u v) := by
  apply valGE_sum
  intro z _
  obtain ⟨a, h₁, hA⟩ := ha u z
  obtain ⟨b, h₂, hB⟩ := path_bound xs z v
  apply valGE_mono _ (valGE_mul hA hB)
  have hp := (Fact.out (p := p.Prime)).pos
  have he : total xs * p = total xs * (p - 1) + total xs := by
    rw [← Nat.mul_succ, show (p - 1).succ = p by omega]
  have hw : total xs - (a+b) ≤ total xs / p := by
    apply (Nat.le_div_iff_mul_le hp).2
    rw [Nat.sub_mul, Nat.mul_comm (a+b) p, Nat.mul_add]
    omega
  omega

/-- Entrywise lower bounds add across disjoint clusters, even if the
intervening integral matrices have nontrivial off-diagonal entries. -/
theorem combine {A B : Kernel p} {a b : ℤ}
    (ha : ∀ i j, valGE p a (A i j)) (hb : ∀ i j, valGE p b (B i j)) (u v : Fin p) :
    valGE p (a+b) (compose A B u v) := by
  apply valGE_sum
  exact fun z _ => valGE_mul (ha u z) (hb z v)

omit [Fact p.Prime] in
/-- With p singular runs and total cost p-1, equality of the prefix
and suffix estimates determines each intermediate low digit. -/
theorem tight_digit (i u : Fin p) {a b : ℕ} (sum : a+b = p-1)
    (hpre : i.val * (p-1) + u.val ≤ p*a)
    (hsuf : (p-i.val)*(p-1) ≤ p*b + u.val) : u = i := by
  have hi := i.isLt
  have hu := u.isLt
  have hy := congrArg (fun k : ℕ => p*k) sum
  simp only [Nat.mul_add] at hy
  have hsum := Nat.sub_add_cancel hi.le
  have hz : (p-i.val)*(p-1) + i.val*(p-1) = p*(p-1) := by
    rw [← Nat.add_mul, hsum]
  have hi' : i.val * p = i.val*(p-1) + i.val := by
    rw [← Nat.mul_succ, show (p-1).succ = p by omega]
  have ha : a = i.val := by
    rcases lt_trichotomy a i.val with lt | eq | gt
    · have h : p*(a+1) ≤ p*i.val := Nat.mul_le_mul_left _ lt
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p i.val] at h
      omega
    · exact eq
    · have h : p*(i.val+1) ≤ p*a := Nat.mul_le_mul_left _ gt
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p i.val] at h
      omega
  have he : p*a = i.val*p := by rw [ha, Nat.mul_comm]
  exact Fin.ext (by omega)

end PathBlock

#print axioms PathBlock.singular_bound
#print axioms PathBlock.cluster_bound
#print axioms PathBlock.combine
#print axioms PathBlock.tight_digit
