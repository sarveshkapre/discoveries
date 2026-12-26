import JumpWindow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Forbidding the sums at positions 0,d,...,(s-1)d, with s ≥ 3 and d ≥ 1. -/
namespace Progression

def offset (s d : ℕ) := ∑ i ∈ Finset.range s, i*d
def along (s d : ℕ) (g : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Finset.range s, g (k+i*d)
def cost (s d : ℕ) (g : ℕ → ℕ) (k : ℕ) := (s-1)*k + offset s d + along s d g k

structure Greedy (s d : ℕ) (a : ℕ → ℕ) : Prop where
  zero : a 0 = 0
  step : ∀ n, a n < a (n+1)
  avoid : ∀ n j, 0 < j → j+(s-1)*d < n → a n ≠ along s d a j
  least : ∀ n x, a n < x → x < a (n+1) →
    ∃ j, 0 < j ∧ j+(s-1)*d < n+1 ∧ x = along s d a j

variable {s d n j : ℕ}

theorem offset_ge (hs : 3 ≤ s) (d : ℕ) : s*d ≤ offset s d := by
  induction s, hs using Nat.le_induction with
  | base =>
    unfold offset
    simp [Finset.sum_range_succ]
    omega
  | succ r hr ih =>
    have h : d ≤ r*d := by simpa using Nat.mul_le_mul_right d (show 1 ≤ r by omega)
    unfold offset at *
    rw [Finset.sum_range_succ, Nat.succ_mul]
    omega

theorem endpoint_le (hs : 3 ≤ s) (d : ℕ) : (s-1)*d ≤ offset s d :=
  le_trans (Nat.mul_le_mul_right d (Nat.sub_le s 1)) (offset_ge hs d)

theorem cost_ge (hs : 3 ≤ s) (d : ℕ) (g : ℕ → ℕ) (k : ℕ) :
    k+offset s d ≤ cost s d g k := by
  have hk : k ≤ (s-1)*k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ s-1 by omega)
  unfold cost
  omega

def H (s d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let j := H s d n + 1
    let g := fun i => if _h : i < n+1 then H s d i else 0
    if cost s d g j ≤ n then j else j-1
termination_by n => n
decreasing_by all_goals omega

def term (s d n : ℕ) := n + H s d n
def cut (s d : ℕ) := cost s d (H s d)

@[simp] theorem h_zero (s d : ℕ) : H s d 0 = 0 := by rw [H]

theorem h_step (hs : 3 ≤ s) (d n : ℕ) : H s d (n+1) =
    if cut s d (H s d n + 1) ≤ n then H s d n + 1 else H s d n := by
  conv => lhs; rw [H]
  let j := H s d n + 1
  let g := fun i => if _ : i < n+1 then H s d i else 0
  change (if cost s d g j ≤ n then j else j-1) = (if cut s d j ≤ n then j else H s d n)
  by_cases e : j+(s-1)*d ≤ n
  · have he : cost s d g j = cut s d j := by
      unfold cut cost along
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have := Nat.mul_le_mul_right d (show i ≤ s-1 by
        have := Finset.mem_range.mp hi
        omega)
      exact dif_pos (by omega)
    rw [he]
    simp [j]
  · have h₁ := cost_ge hs d g j
    have h₂ := cost_ge hs d (H s d) j
    have h₃ := endpoint_le hs d
    unfold cut
    split_ifs <;> omega

theorem h_mono (hs : 3 ≤ s) (d : ℕ) : Monotone (H s d) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [h_step hs]
  split <;> omega

theorem cut_mono (hs : 3 ≤ s) (d : ℕ) : StrictMono (cut s d) := by
  intro a b hab
  have h₁ := Nat.mul_lt_mul_of_pos_left hab (show 0 < s-1 by omega)
  have h₂ : along s d (H s d) a ≤ along s d (H s d) b := by
    unfold along
    exact Finset.sum_le_sum fun i _ => h_mono hs d (Nat.add_le_add_right hab.le _)
  unfold cut cost
  omega

theorem inverse (hs : 3 ≤ s) (hj : 0 < j) (d n : ℕ) :
    j ≤ H s d n ↔ cut s d j < n := by
  induction n generalizing j with
  | zero => simp [hj.ne']
  | succ n ih =>
    have hnext : n ≤ cut s d (H s d n + 1) :=
      Nat.le_of_not_lt (fun h => by have := (ih (j := H s d n+1) (by omega)).mpr h; omega)
    rw [h_step hs]
    by_cases h : j ≤ H s d n
    · have := (ih hj).mp h
      split <;> omega
    · rcases Nat.eq_or_lt_of_le (show H s d n+1 ≤ j by omega) with he | hl
      · subst j
        split <;> omega
      · have := cut_mono hs d hl
        split <;> omega

theorem sum_rank (hs : 3 ≤ s) (d j : ℕ) :
    along s d (term s d) j = cut s d j+j := by
  have hh : s*j = (s-1)*j+j := by
    rw [← Nat.succ_mul (s-1), Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  unfold cut cost along term offset
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hh]
  omega

theorem greedy_term (hs : 3 ≤ s) (d : ℕ) : Greedy s d (term s d) where
  zero := by simp [term]
  step n := by
    have h := h_mono hs d (show n ≤ n+1 by omega)
    unfold term
    omega
  avoid n j hj _ := by
    rw [sum_rank hs]
    have := inverse hs hj d n
    unfold term
    omega
  least n x hx hy := by
    unfold term at hx hy
    have hj : H s d (n+1) = H s d n + 1 := by
      have h := h_step hs d n
      split at h <;> omega
    have h₁ := inverse hs (show 0 < H s d n+1 by omega) d n
    have h₂ := inverse hs (show 0 < H s d n+1 by omega) d (n+1)
    have ht : cut s d (H s d n+1) = n := by omega
    refine ⟨H s d n+1, by omega, ?_, ?_⟩
    · have a := cost_ge hs d (H s d) (H s d n+1)
      have b := endpoint_le hs d
      unfold cut at ht
      omega
    · rw [sum_rank hs]
      omega

theorem prefix_eq {a b : ℕ → ℕ} (h : ∀ i < n, a i = b i) (hr : j+(s-1)*d < n) :
    along s d a j = along s d b j := by
  apply Finset.sum_congr rfl
  intro i hi
  have := Nat.mul_le_mul_right d (show i ≤ s-1 by
    have := Finset.mem_range.mp hi
    omega)
  exact h _ (by omega)

theorem unique {a b : ℕ → ℕ} (ha : Greedy s d a) (hb : Greedy s d b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [ha.zero, hb.zero]
    | succ n =>
      have he := ih n (by omega)
      rcases lt_trichotomy (a (n+1)) (b (n+1)) with h | h | h
      · obtain ⟨r, hr, hrd, hx⟩ := hb.least n _ (he ▸ ha.step n) h
        rw [← prefix_eq ih hrd] at hx
        exact (ha.avoid _ r hr hrd hx).elim
      · exact h
      · obtain ⟨r, hr, hrd, hx⟩ := ha.least n _ (he.symm ▸ hb.step n) h
        rw [prefix_eq ih hrd] at hx
        exact (hb.avoid _ r hr hrd hx).elim

end Progression
