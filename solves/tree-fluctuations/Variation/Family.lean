import Variation.Graft

/-!
# An old vertex gets a fresh family

Suppose one vertex lives in an initial population of n ≥ 2. When the
population reaches j, the vertex's new family has at most j−1 members.
Each possible family size has probability at most n/j.

The proof transports deficits of a test function instead of introducing
a distribution on sizes. This keeps the independence of shape and size
visible through the averaging operation `mean`.
-/

noncomputable section
namespace Variation.Tree
open Finset

theorem after_last (n k : ℕ) (f : Tree → ℝ) :
    after n (k+1) f = after n k (step (n+k) f) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [after,ih,after, Nat.add_right_comm n 1, Nat.add_assoc]

theorem mean_step_local {i : ℕ} (hi : 0 < i) (j : ℕ) (f : Tree → ℝ) :
    mean i (step j f) = (i * mean (i+1) f + ((j:ℝ)-i)*mean i f) / j := by
  have h := mean.step hi f
  rw [mean.div, eq_div_iff (by positivity : (i:ℝ) ≠ 0),mul_comm] at h
  unfold step
  rw [mean.div,mean.add,← h,← mean.mul i ((j:ℝ)-i)]
  congr 2
  exact mean.cong fun _ ht => by rw [ht]

private def loss (c : ℝ) (f : Tree → ℝ) (i : ℕ) := max 0 (c - mean i f)

private def bill (j : ℕ) (c : ℝ) (f : Tree → ℝ) :=
  ∑ i ∈ Ico 1 j, loss c f i

private theorem shift_sum {j : ℕ} (hj : 1 ≤ j) (d : ℕ → ℝ) :
    (∑ i ∈ Ico 1 j, ((i:ℝ)*d (i+1) + ((j:ℝ)-i)*d i)) =
      ((j:ℝ)-1) * ∑ i ∈ Ico 1 (j+1), d i := by
  have shift : ∑ i ∈ Ico 1 j, (i:ℝ)*d (i+1) =
      ∑ i ∈ Ico 1 (j+1), ((i:ℝ)-1)*d i := by
    conv_rhs => rw [sum_eq_sum_Ico_succ_bot (show 1 < j+1 by omega)]
    simp only [Nat.cast_one, sub_self,zero_mul, zero_add]
    rw [← sum_Ico_add' (fun i : ℕ => ((i:ℝ)-1)*d i) 1 j 1]
    simp
  rw [sum_add_distrib,shift,sum_Ico_succ_top hj,sum_Ico_succ_top hj,mul_add]
  rw [add_right_comm, ← sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private theorem bill_step {j : ℕ} (hj : 0 < j) (c : ℝ) (f : Tree → ℝ) :
    (j:ℝ) * bill j c (step j f) ≤ ((j:ℝ)-1) * bill (j+1) c f := by
  rw [bill,bill,← shift_sum hj,mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨p,q⟩ := mem_Ico.mp hi
  have z : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr q.le)
  have k : 0 ≤ loss c f (i+1) := le_max_left _ _
  have l : 0 ≤ loss c f i := le_max_left _ _
  rw [loss,mean_step_local p, mul_max_of_nonneg _ _ (by positivity),mul_zero]
  refine max_le (by positivity) ?_
  have a : c - mean i f ≤ loss c f i := le_max_right _ _
  have b : c - mean (i+1) f ≤ loss c f (i+1) := le_max_right _ _
  rw [mul_sub,mul_div_cancel₀ _ (by positivity : (j:ℝ) ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left a z,
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) i)]

private theorem forward {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (c : ℝ) (f : Tree → ℝ) :
    ((n:ℝ)+k)*bill n c (after n k f) ≤ (n:ℝ)*bill (n+k) c f := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  induction k generalizing f with
  | zero => rw [after,Nat.add_zero,Nat.cast_zero,add_zero]
  | succ k ih =>
    rw [after_last,Nat.cast_succ,← Nat.add_assoc]
    have a := bill_step (by omega : 0 < n+k) c f
    have u : 0 ≤ bill (n+k+1) c f := sum_nonneg fun _ _ => le_max_left _ _
    rw [Nat.cast_add] at a
    have h : bill (n+k) c (step (n+k) f) ≤ bill (n+k+1) c f := by
      exact le_of_mul_le_mul_left (a.trans (mul_le_mul_of_nonneg_right
        (sub_le_self _ zero_le_one) u)) (by positivity)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+k)
    linarith only [mul_le_mul_of_nonneg_left (ih (step (n+k) f))
      (by positivity : 0 ≤ (n:ℝ)+k+1), mul_le_mul_of_nonneg_left a p.le,
      mul_le_mul_of_nonneg_left h p.le]

/-- Growing to at least 2mn gives at least half of a test function's floor
on all fresh family sizes at least m. -/
theorem family {n k m : ℕ} (hn : 2 ≤ n) (h : 2*m*n ≤ n+k)
    {f : Tree → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i, 0 ≤ mean i f) (floor : ∀ i ≥ m, c ≤ mean i f) :
    c/2 ≤ after n k f tip := by
  have a := forward hn k c f
  have b : c - after n k f tip ≤ bill n c (after n k f) := by
    rw [bill]
    have u : 1 ∈ Ico 1 n := mem_Ico.mpr ⟨le_rfl,by omega⟩
    refine le_trans ?_ (single_le_sum (fun i _ => le_max_left (0:ℝ) _) u)
    rw [mean.one]
    exact le_max_right _ _
  have d : bill (n+k) c f ≤ m*c := by
    have z : Ico 1 (n+k) ∩ range m ⊆ range m := inter_subset_right
    rw [bill, ← sum_subset (inter_subset_left (s₁ := Ico 1 (n+k)) (s₂ := range m))
      (fun i a t => show loss c f i = 0 from max_eq_left (sub_nonpos.mpr
        (floor i (le_of_not_gt (fun e => t (mem_inter.mpr ⟨a,mem_range.mpr e⟩))))))]
    calc
      _ ≤ ∑ _ ∈ Ico 1 (n+k) ∩ range m, c :=
        sum_le_sum fun i _ => max_le hc (sub_le_self _ (hf i))
      _ ≤ ∑ _ ∈ range m, c := sum_le_sum_of_subset_of_nonneg z fun _ _ _ => hc
      _ = _ := by simp
  have w : 2*(m:ℝ)*n ≤ (n:ℝ)+k := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+k)
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (n:ℝ)+k),
    a,mul_le_mul_of_nonneg_left d p.le,mul_le_mul_of_nonneg_right w hc]

end Variation.Tree
