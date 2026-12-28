import FiveInitial
import DigitGrowth
import Counterexample

/-! The digit test, exact preperiod and dichotomy for the prescribed start. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

open SignedGreedy.Ternary

def count (q : ℤ) : ℕ → ℤ
  | 0 => 18*(q*q)+66*q+37
  | i+1 => count q i + 2*value q (i+1) + 6*q*(1+digit q i)-4

def Survives (q : ℤ) (n : ℕ) := ∀ i < n, digit q i ≠ 2

def Stops (q : ℤ) (n : ℕ) := Survives q n ∧ digit q n = 2

def Never (q : ℤ) := ∀ i, digit q i ≠ 2

def Unbounded (a : ℕ → ℤ) := ∀ B : ℤ, ∃ i, B < gap a i

theorem stage (g : Greedy (rule (9*q+4)) a) (hq : 4 ≤ q)
    (i : ℕ) (hs : Survives q i) :
    ∃ j : ℕ, ∃ X, (j:ℤ)+3 = count q i ∧ Start (9*q+4) a j X (value q i) := by
  induction i with
  | zero =>
    obtain ⟨j,ij,h⟩ := initial g hq
    exact ⟨j,_,ij,h⟩
  | succ i ih =>
    obtain ⟨j,X,ij,h⟩ := ih (fun k l => hs k (by omega))
    have hp : digit q i = 0 ∨ digit q i = 1 := by
      have := digit_bounds q i
      have := hs i (by omega)
      omega
    obtain ⟨l,Y,w,il,_⟩ := h.next g (digit q i) (value q (i+1)) rfl hp
      (stage_formula q i) (expand q hq i)
    refine ⟨l,Y,?_,w⟩
    rw [count]
    linarith only [ij,il]

theorem exact_gap (g : Greedy (rule (9*q+4)) a) (hq : 4 ≤ q)
    (i : ℕ) (hs : Survives q i) :
    gap a ((count q i).toNat-1)=value q i := by
  obtain ⟨j,_,ij,h⟩ := stage g hq i hs
  rw [show (count q i).toNat-1=j+2 by omega]
  exact h.at_gap

/-- Count gaps starting with the difference of the first two terms.
The next gap after the last exceptional one begins the earliest periodic tail. -/
theorem exact_preperiod (g : Greedy (rule (9*q+4)) a) (hq : 4 ≤ q)
    (i : ℕ) (hs : Stops q i) :
    Alternating a (count q i).toNat ∧
    ∀ k d : ℕ, 0 < d → (∀ j, k ≤ j → gap a (j+d) = gap a j) → (count q i).toNat ≤ k := by
  obtain ⟨j,_,ij,h⟩ := stage g hq i hs.1
  have tail := h.stop g hs.2
  rw [show (count q i).toNat=j+3 by omega]
  refine ⟨tail,?_⟩
  intro k d hd rep
  by_contra! small
  have e := rep (j+2) (by omega)
  have t := (tail.tail (j+2+d) (by omega)).2
  rw [e,h.at_gap] at t
  have := h.big
  omega

theorem never_unbounded (g : Greedy (rule (9*q+4)) a) (hq : 4 ≤ q)
    (hs : Never q) : Unbounded a := by
  have grow (i : ℕ) : (i:ℤ) < value q i := by
    induction i with
    | zero => have := large q hq 0;omega
    | succ i ih => have : value q i < value q (i+1) := growing q hq (Nat.lt_succ_self i);omega
  intro B
  let i := B.toNat
  exact ⟨_,by rw [exact_gap g hq i (fun j _ => hs j)];have := grow i;dsimp [i] at *;omega⟩

theorem periodic_iff (g : Greedy (rule (9*q+4)) a) (hq : 4 ≤ q) :
    PeriodicGaps a ↔ ∃ i, Stops q i := by
  constructor
  · intro hp
    by_contra h
    have never : Never q := by
      intro j hj
      have ex : ∃ k, digit q k = 2 := ⟨_,hj⟩
      exact h ⟨Nat.find ex,fun k hk => Nat.find_min ex hk,Nat.find_spec ex⟩
    obtain ⟨b,hb⟩ := Six.bounded_if_periodic hp
    obtain ⟨k,hk⟩ := never_unbounded g hq never b
    exact (hb k).not_gt hk
  · rintro ⟨i,hs⟩
    have ha := (exact_preperiod g hq i hs).1
    exact ⟨_,2,by decide,fun j hj => (ha.tail j hj).1⟩

theorem unbounded_iff (g : Greedy (rule (9*q+4)) a) (hq : 4 ≤ q) :
    Unbounded a ↔ Never q := by
  refine ⟨?_,never_unbounded g hq⟩
  intro hu j hj
  have ex : ∃ k, digit q k = 2 := ⟨_,hj⟩
  have hp := (periodic_iff g hq).mpr
    ⟨Nat.find ex,fun k hk => Nat.find_min ex hk,Nat.find_spec ex⟩
  obtain ⟨b,hb⟩ := Six.bounded_if_periodic hp
  obtain ⟨k,hk⟩ := hu b
  exact (hb k).not_gt hk

end SignedGreedy.Five
