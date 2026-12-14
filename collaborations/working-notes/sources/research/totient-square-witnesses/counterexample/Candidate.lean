import OMAStatements.S_oeis_a248035

namespace TotientCounterexample.Numerals
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def residue (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := residue a (e / 2) m
    (half * half * (if e % 2 = 0 then 1 else a)) % m
termination_by e
decreasing_by omega

theorem residue_correct (a e m : ℕ) : residue a e m = a ^ e % m := by
  by_cases he : e = 0
  · subst e
    rw [residue, if_pos rfl, pow_zero]
  rw [residue, if_neg he, residue_correct a (e / 2) m]
  have hsplit : e / 2 + e / 2 + e % 2 = e := by omega
  have hpower : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) := by
    rw [← pow_add, ← pow_add, hsplit]
  rw [hpower]
  have hbit : e % 2 = 0 ∨ e % 2 = 1 := by omega
  have hfactor : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
    rcases hbit with h | h <;> simp [h]
  rw [hfactor]
  exact ((Nat.mod_modEq (a ^ (e / 2)) m).mul (Nat.mod_modEq (a ^ (e / 2)) m)).mul
    (Nat.ModEq.refl _)
termination_by e
decreasing_by omega

theorem mem_factors_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hprime : ∀ r ∈ factors, Nat.Prime r) (hd : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rest ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have hr := hprime r List.mem_cons_self
      have h := (Nat.dvd_prime hr).1 hd
      exact List.mem_cons.mpr (Or.inl (h.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun s hs => hprime s (List.mem_cons_of_mem _ hs)) hd))

theorem prime_of_lucas_residues (p a : ℕ) (factors : List ℕ)
    (hprod : factors.prod = p - 1)
    (hprime : ∀ r ∈ factors, Nat.Prime r)
    (hone : residue a (p - 1) p = 1 % p)
    (hproper : ∀ r ∈ factors, residue a ((p - 1) / r) p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · have hcast : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [← hcast, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact (residue_correct a (p - 1) p).symm.trans hone
  · intro q hq hd heq
    rw [← hprod] at hd
    have hmem := mem_factors_of_prime_dvd_prod hq factors hprime hd
    have hcast : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [← hcast, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff] at heq
    exact hproper q hmem ((residue_correct a ((p - 1) / q) p).trans heq)


private theorem certP2 : Nat.Prime 2 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP151507 : Nat.Prime 151507 := by norm_num
private theorem certP223624333 : Nat.Prime 223624333 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 41, 151507]
  · decide
  · simp [certP2, certP3, certP41, certP151507]
  · decide +kernel
  · simp <;> decide +kernel
theorem certP290711632901 : Nat.Prime 290711632901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 13, 223624333]
  · decide
  · simp [certP2, certP5, certP13, certP223624333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP177433 : Nat.Prime 177433 := by norm_num
private theorem certP12420311 : Nat.Prime 12420311 := by
  apply prime_of_lucas_residues _ 7 [2, 5, 7, 177433]
  · decide
  · simp [certP2, certP5, certP7, certP177433]
  · decide +kernel
  · simp <;> decide +kernel
theorem certP223565599 : Nat.Prime 223565599 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 12420311]
  · decide
  · simp [certP2, certP3, certP12420311]
  · decide +kernel
  · simp <;> decide +kernel
end TotientCounterexample.Numerals

namespace TotientCounterexample

def N : ℕ := 482254

def Witness (m : ℕ) : Prop :=
  0 < m ∧ m ≤ N^2 ∧ m + N ∣ m.totient ^ 2 + N.totient ^ 2

theorem disproof_of_exclusion (exclude : ∀ m, ¬ Witness m) :
    ¬ (type_of% @OMA.S_oeis_a248035.main) := by
  intro h
  obtain ⟨m, hm⟩ := (h.2 N (by decide)).2 (by decide)
  exact exclude m hm

/-- Every single-occurrence prime factor yields a divisor of a fixed
integer depending only on its cofactor and the input. -/
theorem cofactor_divisor {n t q : ℕ} (hq : q.Prime) (hqt : ¬q ∣ t)
    (w : t*q+n ∣ (t*q).totient^2+n.totient^2) :
    t*q+n ∣ (t*n.totient)^2 + (t.totient*(n+t))^2 := by
  rw [Nat.mul_comm t q, Nat.totient_mul_of_prime_of_not_dvd hq hqt,
    Nat.mul_comm q t] at w
  obtain ⟨k, hk⟩ := w
  have hq1 := hq.one_le
  have hq' : (q : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) := by omega
  have he : (((q : ℤ)-1)*t.totient)^2+(n.totient:ℤ)^2 =
      ((t:ℤ)*q+n)*k := by
    rw [hq']
    exact_mod_cast hk
  have hd : ((t:ℤ)*q+n) ∣ (t*n.totient:ℤ)^2+(t.totient*(n+t):ℤ)^2 := by
    use (t:ℤ)^2*k+(t.totient:ℤ)^2*((n:ℤ)+2*t-t*q)
    linear_combination (t:ℤ)^2*he
  exact_mod_cast hd

/-- The three classes in the candidate search cover every positive integer,
including one, which has no prime factors. -/
theorem sufficient
    (smooth : ∀ m, (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 10000) → ¬ Witness m)
    (repeated : ∀ t q : ℕ, q.Prime → 10000 < q → q ∣ t → ¬ Witness (t*q))
    (large : ∀ t q : ℕ, q.Prime → 10000 < q → ¬ q ∣ t → 1000000 < t → ¬ Witness (t*q))
    (small : ∀ t q : ℕ, q.Prime → 10000 < q → ¬ q ∣ t → t ≤ 1000000 →
      t*q+N ∣ (t*N.totient)^2 + (t.totient*(N+t))^2 → ¬ Witness (t*q)) :
    ¬ (type_of% @OMA.S_oeis_a248035.main) := by
  apply disproof_of_exclusion
  intro m h
  by_cases hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 10000
  · exact smooth m hs h
  · push Not at hs
    obtain ⟨q, hq, ⟨t,rfl⟩, hbig⟩ := hs
    rw [Nat.mul_comm q t] at h
    by_cases hr : q ∣ t
    · exact repeated t q hq hbig hr h
    by_cases ht : t ≤ 1000000
    · exact small t q hq hbig hr ht (cofactor_divisor hq hr h.2.2) h
    exact large t q hq hbig hr (by omega) h

end TotientCounterexample

namespace TotientCounterexample

set_option maxRecDepth 100000

theorem totient_N : N.totient = 241126 := by
  change Nat.totient (2 * 241127) = _
  rw [Nat.totient_mul (by decide +kernel), Nat.totient_prime Nat.prime_two,
    Nat.totient_prime (by norm_num : Nat.Prime 241127)]

/-- Even without the quadratic bound, a prime m cannot be a witness for this input. -/
theorem no_prime_witness {q : ℕ} (hq : q.Prime)
    (w : q + N ∣ q.totient^2 + N.totient^2) : False := by
  have h := cofactor_divisor (n := N) (t := 1) hq hq.not_dvd_one (by simpa only [one_mul] using w)
  simp only [one_mul, Nat.totient_one, totient_N] at h
  change q + 482254 ∣ 290711632901 at h
  have hP := Numerals.certP290711632901
  rcases (Nat.dvd_prime hP).mp h with h | h
  · omega
  · have he : q = 290711150647 := by omega
    have hd : 89 ∣ q := by rw [he]; decide
    rcases (Nat.dvd_prime hq).mp hd with hl | hr <;> omega

/-- This input satisfies the unbounded existence clause. -/
theorem above_bound_witness :
    N^2 < 7657568896948 ∧ 7657568896948 + N ∣
      Nat.totient 7657568896948 ^ 2 + N.totient ^ 2 := by
  constructor
  · decide
  · have hφ : Nat.totient 7657568896948 = 3828337300152 := by
      change Nat.totient ((4 * 8563) * 223565599) = _
      rw [Nat.totient_mul (by decide +kernel), Nat.totient_mul (by decide +kernel),
        Nat.totient_prime (by norm_num : Nat.Prime 8563),
        Nat.totient_prime Numerals.certP223565599]
      decide
    rw [hφ, totient_N]
    exact ⟨1913944981490, by decide⟩

end TotientCounterexample

#print axioms TotientCounterexample.sufficient
#print axioms TotientCounterexample.no_prime_witness
#print axioms TotientCounterexample.above_bound_witness
