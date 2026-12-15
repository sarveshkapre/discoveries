import SieveReduction

/-! Isolate the hypotheses supplied by analysis and by the finite search. -/
namespace IntervalLCM
open Finset

def noPrimes (m k : ℕ) := ∀ p ∈ terms m k, ¬ p.Prime

theorem prime_free {n m k : ℕ} (hd : n+k ≤ m) (eq : M n k = M m k) : noPrimes m k := by
  intro p hy hp
  have h : p^1 ∣ M n k := by rw [eq,pow_one];exact term_dvd hy
  obtain ⟨x,hx,hq⟩ := locate hp (by decide) h
  rw [pow_one] at hq
  have le := Nat.le_of_dvd (term_pos hx) hq
  exact (not_lt_of_ge ((le.trans (bounds hx).2).trans hd)) (bounds hy).1

def analyticReduction : Prop := ∀ m k a : ℕ, 2 ≤ k → k ≤ m →
  2*a ≤ k+1 → noPrimes m k → bounded m k a → m < 15000000000 ∧ k ≤ 382

def gridTest (n m k : ℕ) : Prop := rough m k = ∅ ∨
  ∃ s t : ℕ, 2 ≤ s ∧ s ≤ 72 ∧ 0 < t ∧ t < s ∧ s.Coprime t ∧
    s ∣ (rough m k).gcd id ∧ width n m k s t ≤ 18*(k-1) ∧
    ∀ y ∈ rough m k, aligned n k s t y

def finiteCheck : Prop := ∀ n m k : ℕ, 2 ≤ k → n+k ≤ m → noPrimes m k →
  m < 15000000000 → k ≤ 382 → gridTest n m k → M n k ≠ M m k

theorem large_power (hA : analyticReduction) (hF : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k) :
    (rough m k).Nonempty := by
  by_contra hne
  have h := not_nonempty_iff_eq_empty.mp hne
  have hp := prime_free hd eq
  obtain ⟨hb,hk'⟩ := hA m k 0 hk (by omega) (by omega) hp (no_rough h)
  exact hF n m k hk hd hp hb hk' (Or.inl h) eq

theorem width_exclusion (hA : analyticReduction) (hF : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k)
    {s t : ℕ} (hs : 2 ≤ s) (ht : 0 < t) (hc : s.Coprime t) :
    18*(k-multiplicity n m k s t) < width n m k s t := by
  by_contra! hh
  have hp := prime_free hd eq
  have hb := compressed_bound hk hd hs ht hc eq hh
  obtain ⟨hm,hk'⟩ := hA m k _ hk (by omega) (half_count hk hs ht hc).1 hp hb
  have hn := large_power hA hF hk hd eq
  obtain ⟨hg,hst,ho,he,ha⟩ := candidates hk hd hs ht hc eq hh hn
  exact hF n m k hk hd hp hm hk' (Or.inr ⟨s,t,hs,hst,ht,ho,hc,hg,he,ha⟩) eq

theorem separation (hA : analyticReduction) (hF : finiteCheck)
    {n m k : ℕ} (hk : 2 ≤ k) (hd : n+k ≤ m) (eq : M n k = M m k) :
    n+17*k+2 ≤ m := by
  obtain ⟨y,hy⟩ := large_power hA hF hk hd eq
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  have hu : ¬ aligned n k 1 1 y := by
    rintro ⟨x,hx,hxy⟩
    simp only [one_mul] at hxy
    have := (bounds hx).2
    have := (bounds hy).1
    omega
  by_contra! h
  have hw : width n m k 1 1 ≤ 18*k := by unfold width;simp only [one_mul];omega
  exact hn (dvd_trans (unaligned_smooth eq hy hu) (mono_M hw))

end IntervalLCM
#print axioms IntervalLCM.prime_free
#print axioms IntervalLCM.large_power
#print axioms IntervalLCM.width_exclusion
#print axioms IntervalLCM.separation
