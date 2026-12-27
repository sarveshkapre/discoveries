module

public import PACosts

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
namespace Config
variable (p : Config)

open Classical in
lemma kernel_mean (y : ℝ) {n : ℕ} (hm : p.D ≤ (n:ℝ)+1) :
    (∑ i ∈ range n, d i * (p.C (((i:ℝ)+1)/(n+1)) y * ((i:ℝ)+1))) ≤
      b n * (2/p.B * ((n:ℝ)+1)) := by
  have a := p.pos
  have h := short_sum y p.b1 p.db hm
  apply le_of_mul_le_mul_left _ (show 0 < 2 * p.B by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range n, (b i + (if near p.D y n i then b i else 0) * p.B^2) := by
      apply sum_le_sum
      intro i _
      rw [d_eq,C]
      by_cases e : near p.D y n i
      · rw [if_pos e]
        unfold near at e
        rw [if_pos e]
        have h₁ : 0 ≤ b i := (bp i).le
        field_simp
        linarith
      · rw [if_neg e]
        unfold near at e
        rw [if_neg e]
        field_simp
        ring_nf
        exact le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,b_sum]
      have v : 2 * p.B * (b n * (2 / p.B * ((n:ℝ)+1))) = 4 * b n * ((n:ℝ)+1) := by
        field_simp
        ring
      rw [v]
      linarith [bp n]

lemma kernel (y r : ℝ) {n : ℕ} (hm : p.D ≤ (n:ℝ)+1) (hr : 0 ≤ r)
    (f : Tree → ℝ) (hf : ∀ i, E i f ≤ ((i:ℝ)+1)*r) :
    E n (K (fun x => p.C (w x / (n+1)) y * f x)) ≤ 2/p.B*((n:ℝ)+1)*r := by
  apply le_of_mul_le_mul_left _ (bp n)
  rw [child_law,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.kernel_mean y hm) hr)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have a : E i (fun x => p.C (w x / (n+1)) y * f x) =
      p.C (((i:ℝ)+1)/(n+1)) y * E i f := by
    rw [← Emul]
    apply Econgr
    intro t ht
    rw [w_of ht]
  rw [a, mul_assoc (d i),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hf i) (p.cn _ _)) (dp i).le

theorem align_mean (h : ℕ) (y : Tree) (n : ℕ) :
    E n (p.align h y) ≤ ((n:ℝ)+1) * ((2/p.B)^h * w y) := by
  have pb := p.pos
  have hp := wp y
  induction h generalizing y n with
  | zero =>
    change E n w ≤ _
    rw [Evalue (n := n) (f := w) (c := (n:ℝ)+1) (fun t ht => w_of ht),pow_zero,one_mul]
    exact le_mul_of_one_le_right (by positivity) (w_one y)
  | succ h ih =>
    by_cases e : (n:ℝ)+1 < p.D
    · apply Ele
      intro t ht
      rw [align, if_pos (by rw [w_of ht]; exact e)]
      positivity
    let g (v x : Tree) := p.C (w x / (n+1)) (w v / w y) * p.align h v x
    have u : E n (p.align (h+1) y) =
        E n (fun t => S (kids y) (fun v => K (g v) t)) := by
      apply Econgr
      intro t ht
      rw [align,if_neg (by rw [w_of ht]; exact e)]
      unfold K g
      rw [w_of ht]
      exact Scomm (kids t) (kids y) (fun x v => p.C (w x/(n+1)) (w v / w y) * p.align h v x)
    rw [u,ES]
    calc
      _ ≤ S (kids y) (fun v => 2/p.B*((n:ℝ)+1)*((2/p.B)^h * w v)) := by
        apply Smono
        intro v _
        have hv := wp v
        exact p.kernel (w v / w y) _ (le_of_not_gt e) (by positivity)
          (p.align h v) (fun i => ih v i hv)
      _ ≤ _ := by
        rw [Smul,Smul,child_size,pow_succ]
        have hp' : 0 ≤ 2/p.B*((n:ℝ)+1)*(2/p.B)^h := by positivity
        linarith
end Config
end PA
