module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/- Chardine, arXiv:2612.03291, Conjecture 7.3. All indices are step departures. -/
namespace Strip
open Finset
open scoped Classical
noncomputable section
def Walk (u : ℕ → ℤ) (n : ℕ) := ∀ i < n, u (i+1) = u i + 1 ∨ u (i+1) = u i - 1
def Up (u : ℕ → ℤ) (i : ℕ) := u (i+1) = u i + 1
def Witness (u : ℕ → ℤ) (s t : ℕ) :=
  s < t ∧ u t = u s + 1 ∧ ∑ i ∈ Ico s t, (u i - u s) = -1
def Hit (u : ℕ → ℤ) (t : ℕ) := Up u t ∧ ∃ s, Witness u s t
def Prev (u : ℕ → ℤ) (t : ℕ) := ∃ k, t=k+1 ∧ Hit u k
def flow (u : ℕ → ℤ) (y : ℤ) (i : ℕ) : ℤ :=
  if Up u i then 2*(y-u i)-3 else 0
def quad (r h : ℤ) := (h-r)*(h-r+1)
variable {u : ℕ → ℤ} {s t n : ℕ}

lemma balance (h : Walk u n) (ht : t ≤ n) (w : Witness u s t) :
    ∑ i ∈ Ico s t, flow u (u t) i = 0 := by
  have eq : -2 * (∑ i ∈ Ico s t, flow u (u t) i) =
      2 * (∑ i ∈ Ico s t, (u i-u s)) + (quad (u s) (u t) - quad (u s) (u s)) := by
    rw [← sum_Ico_sub (fun i => quad (u s) (u i)) w.1.le,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    unfold flow Up quad
    rcases h i ((mem_Ico.mp hi).2.trans_le ht) with a|a
    · rw [ite_eq_left a,a,w.2.1]; ring
    · rw [ite_eq_right (by omega),a]; ring
  rw [w.2.2,w.2.1] at eq
  simp [quad] at eq
  rw [← w.2.1] at eq
  omega

theorem double_up (h : Walk u n) (ht : t ≤ n) (w : Witness u s t) :
    ∃ k, k ∈ Ico s t ∧ k+1 ∈ Ico s t ∧ u k = u t - 2 ∧ Up u k ∧ Up u (k+1) := by
  let S := (Ico s t).filter (fun i => u i < u s)
  have ne : S.Nonempty := by
    by_contra no
    have pos : 0 ≤ ∑ i ∈ Ico s t, (u i - u s) := by
      refine sum_nonneg fun i hi => ?_
      exact sub_nonneg.mpr (le_of_not_gt fun bad => no ⟨i,mem_filter.mpr ⟨hi,bad⟩⟩)
    rw [w.2.2] at pos
    omega
  let k := S.max' ne
  obtain ⟨hk,lk⟩ := mem_filter.mp (S.max'_mem ne)
  change k ∈ Ico s t at hk
  change u k < u s at lk
  have sup (i) (lo : k < i) (hi : i ≤ t) : u s ≤ u i := by
    by_cases e : i=t
    · rw [e,w.2.1];omega
    by_contra! small
    have m : i ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hk).1.trans lo.le,by omega⟩,small⟩
    exact lo.not_ge (S.le_max' i m)
  have ⟨a,b⟩ := mem_Ico.mp hk
  have x := sup (k+1) (by omega) b
  have z := h k (by omega)
  have endp := w.2.1
  have lt : k+1 < t := by
    by_contra! bad
    have e : t=k+1 := by omega
    rw [e] at endp
    omega
  have y := sup (k+1+1) (by omega) lt
  have r := h (k+1) (by omega)
  unfold Up
  exact ⟨k,hk,mem_Ico.mpr ⟨by omega,lt⟩,by omega,by omega,by omega⟩
end
end Strip
