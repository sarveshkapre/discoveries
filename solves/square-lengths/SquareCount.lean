import SquareTypes
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Counting all the exceptional normal forms, then including the equal
intervals, their multiplicities and the orientation choices. -/
namespace SquareTypes
open Finset
set_option maxHeartbeats 900000

def tris (N : ℕ) : Finset R :=
  if 12 ∣ N then (Icc 1 (N/24)).image (family N) else ∅

def rare (N : ℕ) : Finset R :=
  if 0 < N ∧ 60 ∣ N then {One N,Two N,Three N,Four N} else ∅

def extras (N : ℕ) : Finset R := tris N ∪ rare N

theorem mem_tris (N : ℕ) (r : R) :
    r ∈ tris N ↔ 12 ∣ N ∧ ∃ t : ℕ, 0 < t ∧ 24*t ≤ N ∧ r = family N t := by
  unfold tris
  split
  next h =>
    simp only [h,true_and,mem_image,mem_Icc]
    constructor
    · rintro ⟨t,⟨ha,hb⟩,rfl⟩
      exact ⟨t,by omega,by omega,rfl⟩
    · rintro ⟨t,ha,hb,rfl⟩
      exact ⟨t,⟨by omega,by omega⟩,rfl⟩
  next h => simp [h]

theorem mem_rare (N : ℕ) (r : R) :
    r ∈ rare N ↔ 0 < N ∧ 60 ∣ N ∧ (r=One N ∨ r=Two N ∨ r=Three N ∨ r=Four N) := by
  unfold rare
  split
  next h => simp [h.1,h.2]
  next h => simp only [notMem_empty,false_iff]; tauto

theorem mem_extras (N : ℕ) (r : R) : r ∈ extras N ↔ Fits N r := by
  rw [extras,mem_union,mem_tris,mem_rare,characterization]
  rfl

theorem card_tris (N : ℕ) :
    (tris N).card = if 12 ∣ N then N/24 else 0 := by
  unfold tris
  split
  · have hi : Function.Injective (family N) := by
      intro a b e
      have h := congrArg R.k e
      simp only [family] at h
      omega
    rw [card_image_of_injective _ hi, Nat.card_Icc]
    omega
  · rfl

theorem card_rare (N : ℕ) :
    (rare N).card = if 0 < N ∧ 60 ∣ N then 4 else 0 := by
  unfold rare
  split
  next h =>
    have h12 : One N ≠ Two N := by
      intro e; have h' := congrArg R.k e; simp only [One,Two,special] at h'; omega
    have h13 : One N ≠ Three N := by
      intro e; have h' := congrArg R.k e; simp only [One,Three,special] at h'; omega
    have h14 : One N ≠ Four N := by
      intro e; have h' := congrArg R.i e; simp only [One,Four,special] at h'; omega
    have h23 : Two N ≠ Three N := by
      intro e; have h' := congrArg R.l e; simp only [Two,Three,special] at h'; omega
    have h24 : Two N ≠ Four N := by
      intro e; have h' := congrArg R.i e; simp only [Two,Four,special] at h'; omega
    have h34 : Three N ≠ Four N := by
      intro e; have h' := congrArg R.i e; simp only [Three,Four,special] at h'; omega
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals simp [h12,h13,h14,h23,h24,h34]
  next => rfl

theorem separate (N : ℕ) : Disjoint (tris N) (rare N) := by
  rw [disjoint_left]
  intro r ha hb
  obtain ⟨_,t,ht,hb',rfl⟩ := (mem_tris N r).mp ha
  obtain ⟨hp,hd,h⟩ := (mem_rare N _).mp hb
  rcases h with he|he|he|he
  all_goals
    have hi := congrArg R.i he
    have hk := congrArg R.k he
    simp only [family,One,Two,Three,Four,special] at hi hk
    omega

theorem count_extras (N : ℕ) :
    (extras N).card = (if 12 ∣ N then N/24 else 0) +
      if 0 < N ∧ 60 ∣ N then 4 else 0 := by
  rw [extras,card_union_of_disjoint (separate N),card_tris,card_rare]

theorem no_extras {N : ℕ} (h : ¬4 ∣ N) : extras N = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact h (all_asymmetric ((mem_extras N r).mp hr)).1

/-- For i=t+1, the centred interval contributes once and t asymmetric
intervals have two independent signs, hence 1 + 4t. -/
def equalPairs (n : ℕ) := ∑ t ∈ range n, (1+4*t)

theorem equal_pairs (n : ℕ) : equalPairs n+n = 2*n^2 := by
  induction n with
  | zero => simp [equalPairs]
  | succ n ih =>
    unfold equalPairs at ih ⊢
    rw [sum_range_succ]
    calc
      _ = ((∑ t ∈ range n, (1+4*t))+n) + (2+4*n) := by ring
      _ = _ := by rw [ih]; ring

def count (n : ℕ) := n * (equalPairs n + 8*(extras (4*n)).card)

theorem formula (n : ℕ) (hn : 0 < n) :
    count n = n^2*(2*n-1) + (if 3 ∣ n then 8*n*(n/6) else 0)
      + if 15 ∣ n then 32*n else 0 := by
  have h := equal_pairs n
  have he : equalPairs n = n*(2*n-1) := by
    rw [Nat.mul_sub,Nat.mul_one,show n*(2*n)=2*n^2 by ring]
    omega
  unfold count
  simp only [he,count_extras,show 12 ∣ 4*n ↔ 3 ∣ n by omega,
      show (0 < 4*n ∧ 60 ∣ 4*n) ↔ 15 ∣ n by omega,show 4*n/24=n/6 by omega]
  split_ifs <;> ring

end SquareTypes
#print axioms SquareTypes.formula
#print axioms SquareTypes.mem_extras
#print axioms SquareTypes.no_extras
