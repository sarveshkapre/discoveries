import ProgressionWindow
import Mathlib.Tactic.NormNum

namespace Progression
variable {s d n : ℕ}

/-- No forbidden value can be skipped before the first window ends. -/
theorem initial (hs : 3 ≤ s) (hn : n ≤ s*d) : H s d n = 0 := by
  by_contra h
  have hh := (inverse hs (Nat.pos_of_ne_zero h) d n).mp le_rfl
  have h₁ := cost_ge hs d (H s d) (H s d n)
  have h₂ := offset_ge hs d
  unfold cut at hh
  omega

theorem mass_initial (hs : 3 ≤ s) (hn : n ≤ s*d) : mass s d n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mass_succ, initial hs hn, ih (by omega)]
    simp

theorem win_nonpos (hs : 3 ≤ s) (d n : ℕ) : window s d n ≤ 0 := by
  have h := (trapped hs d n).2
  simpa [window, mass_initial hs (show s*d ≤ s*d from le_rfl), mass] using h

theorem along_mono (hs : 3 ≤ s) (d : ℕ) : Monotone (along s d (H s d)) := by
  intro a b h
  unfold along
  exact Finset.sum_le_sum fun i _ => h_mono hs d (Nat.add_le_add_right h _)

/-- Pointwise bound obtained by grouping the window in d rows of s entries. -/
theorem area_lower (hs : 3 ≤ s) (d n t : ℕ) :
    (t:ℤ) * along s d (H s d) (n+1) ≤ area s d (n+t) - area s d n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc n t 1, area_step]
    have h := along_mono hs d (show n+1 ≤ n+t+1 by omega)
    push_cast
    rw [add_mul, one_mul]
    omega

theorem along_upper (hs : 3 ≤ s) (hd : 0 < d) (n : ℕ) :
    along s d (H s d) (n+1) ≤ n := by
  have hh := area_lower hs d n d
  rw [area_delta] at hh
  have hu := win_nonpos hs d n
  unfold window at hu
  have hp : 0 < (d:ℤ) := by omega
  have h : (d:ℤ) * (along s d (H s d) (n+1):ℤ) ≤ (d:ℤ)*n := by omega
  have := le_of_mul_le_mul_left h hp
  omega

theorem cut_upper (hs : 3 ≤ s) (hd : 0 < d) {j : ℕ} (hj : 0 < j) :
    cut s d j < s*j+offset s d := by
  have mul : s*j = (s-1)*j+j := by
    rw [← Nat.succ_mul (s-1), Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have he : along s d (H s d) j < j := by
    cases j with
    | zero => omega
    | succ j => exact Nat.lt_succ_of_le (along_upper hs hd j)
  unfold cut cost
  omega

theorem h_lower (hs : 3 ≤ s) (hd : 0 < d) (n : ℕ) :
    n+1 ≤ s * H s d n + s + offset s d := by
  have h := inverse hs (show 0 < H s d n+1 by omega) d n
  have hu := cut_upper hs hd (show 0 < H s d n+1 by omega)
  rw [Nat.mul_add, Nat.mul_one] at hu
  omega

theorem cut_lower (hs : 3 ≤ s) (hd : 0 < d) (j : ℕ) :
    s*j ≤ cut s d j + s := by
  have h : ∑ i ∈ Finset.range s, (j+i*d+1) ≤
      ∑ i ∈ Finset.range s, (s*H s d (j+i*d)+s+offset s d) :=
    Finset.sum_le_sum fun i _ => h_lower hs hd _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
  change s*j + offset s d + s ≤ s*along s d (H s d) j + s*s + s*offset s d at h
  have h₁ : j ≤ along s d (H s d) j + s + offset s d := by
    apply le_of_mul_le_mul_left _ (show 0 < s by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have h₂ : s*j = (s-1)*j+j := by
    rw [← Nat.succ_mul (s-1), Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  unfold cut cost
  omega

/-- All arithmetic progressions of positions yield bounded deviation, whether or
not their residues are distinct. -/
theorem bounded {a : ℕ → ℕ} (hs : 3 ≤ s) (hd : 0 < d) (ha : Greedy s d a)
    {j : ℕ} (hj : 0 < j) :
    (s+1)*j ≤ along s d a j + s ∧ along s d a j < (s+1)*j + offset s d := by
  rw [unique ha (greedy_term hs d), sum_rank hs, Nat.add_mul, Nat.one_mul]
  have hl := cut_lower hs hd j
  have hu := cut_upper hs hd hj
  omega

/-- Positions 0, 3 and 6 are congruent modulo three, yet the entire
forbidden-sum deviation is confined to the interval from 1 through 8. -/
theorem three_six :
    (∃! a, Greedy 3 3 a) ∧
    (0 % 3 = 3 % 3 ∧ 3 % 3 = 6 % 3) ∧
    ∀ a, Greedy 3 3 a → ∀ j > 0, 4*j+1 ≤ a j + a (j+3) + a (j+6) ∧
      a j + a (j+3) + a (j+6) ≤ 4*j+8 := by
  have hs : 3 ≤ 3 := le_rfl
  have hd : 0 < 3 := by decide
  refine ⟨⟨term 3 3, greedy_term hs 3, fun _ ha => unique ha (greedy_term hs 3)⟩,
    ⟨rfl, rfl⟩, ?_⟩
  intro a ha j hj
  have hu := (bounded hs hd ha hj).2
  rw [unique ha (greedy_term hs 3)] at hu ⊢
  have e₀ := h_lower hs hd j
  have e₁ := h_lower hs hd (j+3)
  have e₂ := h_lower hs hd (j+6)
  norm_num [along, offset, term, Finset.sum_range_succ] at hu e₀ e₁ e₂ ⊢
  omega

#print axioms bounded
#print axioms three_six
end Progression
