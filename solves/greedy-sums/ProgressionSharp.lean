import ProgressionBound
import Mathlib.Tactic.Ring
namespace Progression
open Finset
variable {s d n : ℕ}

lemma twice (s : ℕ) : offset s 2 + s = s*s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold offset at *
    rw [sum_range_succ]
    rw [Nat.succ_mul, Nat.mul_succ s s]
    omega

lemma many (hs : 3 ≤ s) (hd : 2 ≤ d) (j : ℕ) :
    j ≤ along s d (H s d) j + offset s d := by
  have h : ∑ i ∈ range s, (j+i*d+1) ≤
      ∑ i ∈ range s, (s*H s d (j+i*d)+s+offset s d) :=
    sum_le_sum fun i _ => h_lower hs (by omega) _
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at h
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at h
  change s*j + offset s d + s ≤ s*along s d (H s d) j + s*s + s*offset s d at h
  have h₂ : offset s 2 ≤ offset s d :=
    sum_le_sum (fun i _ => Nat.mul_le_mul_left i hd)
  have h₃ := twice s
  apply le_of_mul_le_mul_left _ (show 0 < s by omega)
  rw [Nat.mul_add]
  omega

lemma consecutive (hs : 3 ≤ s) (j : ℕ) :
    j ≤ along s 1 (H s 1) j + offset s 1 := by
  by_cases he : j ≤ offset s 1
  · omega
  let q := (j-offset s 1)/s
  let r := (j-offset s 1)%s
  let u := s-r
  have hr : r < s := Nat.mod_lt _ (by omega)
  have hur : u+r=s := Nat.sub_add_cancel hr.le
  have hq : s*q+r=j-offset s 1 := Nat.div_add_mod (j-offset s 1) s
  have h₁ (i : ℕ) : q ≤ H s 1 (j+i) := by
    by_contra! h'
    have hi := h_lower hs (by decide : 0 < 1) (j+i)
    have hh := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h')
    rw [Nat.mul_succ] at hh
    omega
  have h₂ (i : ℕ) : q+1 ≤ H s 1 (j+(u+i)) := by
    by_contra! h'
    have hi := h_lower hs (by decide : 0 < 1) (j+(u+i))
    have hh := Nat.mul_le_mul_left s (show H s 1 (j+(u+i)) ≤ q by omega)
    omega
  have hl : u*q+r*(q+1) ≤ along s 1 (H s 1) j := by
    unfold along
    simp only [Nat.mul_one]
    conv => rhs; arg 1; rw [← hur]
    rw [sum_range_add]
    apply Nat.add_le_add
    · simpa only [sum_const,card_range,smul_eq_mul] using
        (sum_le_sum (s := range u) (fun i _ => h₁ i))
    · simpa only [sum_const,card_range,smul_eq_mul] using
        (sum_le_sum (s := range r) (fun i _ => h₂ i))
  rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_mul,hur] at hl
  omega

theorem cut_nonneg (hs : 3 ≤ s) (hd : 0 < d) (j : ℕ) :
    s*j ≤ cut s d j := by
  have h : j ≤ along s d (H s d) j + offset s d := by
    by_cases he : d = 1
    · subst d
      exact consecutive hs j
    exact many hs (by omega) j
  have h₂ : s*j = (s-1)*j+j := by
    rw [← Nat.succ_mul (s-1), Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  unfold cut cost
  omega

def loss (s : ℕ) (a : ℕ → ℕ) (n : ℕ) := n+(n-1)/s-a n

lemma loss_range (hs : 3 ≤ s) (hd : 0 < d) (hn : 0 < n) :
    term s d n ≤ n+(n-1)/s ∧
    loss s (term s d) n ≤ (offset s d+s-2)/s := by
  have hp : 0 < s := by omega
  constructor
  · unfold term
    apply Nat.add_le_add_left
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
    by_cases he : H s d n = 0
    · simp [he]
    have h := (inverse hs (Nat.pos_of_ne_zero he) d n).mp le_rfl
    have h' := cut_nonneg hs hd (H s d n)
    omega
  · unfold loss term
    have h := h_lower hs hd n
    have hu := Nat.div_mul_le_self (n-1) s
    rw [Nat.mul_comm] at hu
    have hl := Nat.mod_lt (offset s d+s-2) hp
    have he := Nat.div_add_mod (offset s d+s-2) s
    have hx := Nat.zero_le ((offset s d+s-2)/s)
    by_contra! h'
    have hc := Nat.mul_le_mul_left s
      (show H s d n + (offset s d+s-2)/s + 1 ≤ (n-1)/s by omega)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hc
    omega

lemma loss_hit (hs : 3 ≤ s) (d : ℕ) :
    loss s (term s d) (offset s d+s-1) = (offset s d+s-2)/s := by
  have h : H s d (offset s d+s-1) = 0 := by
    by_contra! he
    have hu := (inverse hs (Nat.pos_of_ne_zero he) d _).mp le_rfl
    have hx := Nat.mul_le_mul_left (s-1)
      (show 1 ≤ H s d (offset s d+s-1) by omega)
    rw [Nat.mul_one] at hx
    unfold cut cost at hu
    omega
  unfold loss term
  rw [h, Nat.add_zero, Nat.add_sub_cancel_left, Nat.sub_sub]

theorem all_progressions (hs : 3 ≤ s) (hd : 0 < d) :
    (∃! a, Greedy s d a) ∧ ∀ a, Greedy s d a →
    (∀ j > 0, (s+1)*j ≤ along s d a j ∧ along s d a j < (s+1)*j+offset s d) ∧
    (∀ n > 0, a n ≤ n+(n-1)/s ∧ loss s a n ≤ (offset s d+s-2)/s) ∧
    loss s a (offset s d+s-1) = (offset s d+s-2)/s := by
  refine ⟨⟨term s d,greedy_term hs d,fun _ ha => unique ha (greedy_term hs d)⟩,?_⟩
  intro a ha
  rw [unique ha (greedy_term hs d)]
  refine ⟨?_,fun _ hn => loss_range hs hd hn,loss_hit hs d⟩
  intro j hj
  rw [sum_rank hs, Nat.add_mul, Nat.one_mul]
  have hl := cut_nonneg hs hd j
  have hu := cut_upper hs hd hj
  omega

#print axioms all_progressions
end Progression
