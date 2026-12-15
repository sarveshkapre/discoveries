import PeriodWitness

/-! Exact optimization at length six, given the divisor saving from
    the short orders 2,3,4,5 and the impossibility at multiples of 6. -/
namespace SixCycleBonus
open CyclicThreshold PeriodWitness

def savings (n : ℕ) : ℕ :=
  (if 4 ∣ n then 1 else 0) + (if 5 ∣ n then 1 else 0)

def valid (k n : ℕ) : Bool := decide (¬ 6 ∣ n ∧ n/2 ≤ k + savings n)

def correction (k : ℕ) : ℕ :=
  if valid k (2*k+4) then 3 else if valid k (2*k+3) then 2
  else if valid k (2*k+2) then 1 else 0

theorem upper {k n : ℕ} (ok : feasible savings 6 k n) : n ≤ 2*k+4 := by
  have h := ok.2
  unfold savings at h
  split_ifs at h <;> omega

theorem accurate (k : ℕ) : best savings 6 k (2*k+1+correction k) := by
  have yes (x : ℕ) : valid k x = true ↔ feasible savings 6 k x := by
    simp [valid,feasible]
  have lo : feasible savings 6 k (2*k+1) := base savings ⟨3,rfl⟩ k
  unfold correction
  split_ifs with a b c
  · exact ⟨(yes _).mp a,fun _ h => upper h⟩
  · refine ⟨(yes _).mp b,?_⟩
    intro n hn
    have := upper hn
    have neq : n ≠ 2*k+4 := fun e => a ((yes _).mpr (e ▸ hn))
    omega
  · refine ⟨(yes _).mp c,?_⟩
    intro n hn
    have := upper hn
    have na : n ≠ 2*k+4 := fun e => a ((yes _).mpr (e ▸ hn))
    have nb : n ≠ 2*k+3 := fun e => b ((yes _).mpr (e ▸ hn))
    omega
  · refine ⟨lo,?_⟩
    intro n hn
    have := upper hn
    have na : n ≠ 2*k+4 := fun e => a ((yes _).mpr (e ▸ hn))
    have nb : n ≠ 2*k+3 := fun e => b ((yes _).mpr (e ▸ hn))
    have nc : n ≠ 2*k+2 := fun e => c ((yes _).mpr (e ▸ hn))
    omega

theorem thirty : repeats correction 30 := by
  intro k
  have p : ∀ m, savings (m + 2*30) = savings m := by
    intro m; unfold savings; split_ifs <;> omega
  have v := periodic p (by decide : 6 ∣ 2*30) (accurate k)
  have w := accurate (k+30)
  have a := v.2 _ w.1
  have b := w.2 _ v.1
  omega

theorem least : ∀ t, 0 < t → repeats correction t → 30 ≤ t := by
  apply minimal (by decide) thirty
  intro p hp hd
  have num := hp.two_le
  have next : p = 2 ∨ p = 3 ∨ p = 5 := by
    have h : p ∣ 2*(3*5) := hd
    rcases hp.dvd_mul.mp h with h|h
    · exact Or.inl (le_antisymm (Nat.le_of_dvd (by decide) h) num)
    · rcases hp.dvd_mul.mp h with a|a
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp a))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp a))
  rcases next with rfl|rfl|rfl
  · exact ⟨0,1,by decide⟩
  · exact ⟨3,2,by decide⟩
  · exact ⟨0,1,by decide⟩

theorem eight : best savings 6 8 20 := accurate 8

#print axioms upper
#print axioms accurate
#print axioms thirty
#print axioms least
#print axioms eight
end SixCycleBonus
