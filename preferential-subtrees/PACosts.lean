module

public import PAShort
public import PAQuarter

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
/-- Separation in relative branch size, and amplification when sizes agree. -/
structure Config where
  B : ℝ
  D : ℝ
  b1 : 1 ≤ B
  db : 16 * B^4 ≤ D

namespace Config
variable (p : Config)

lemma pos : 0 < p.B := by linarith [p.b1]
lemma large : 1 ≤ p.D := by
  have e := one_le_pow₀ p.b1 (n := 4)
  linarith [p.db]
lemma dpos : 0 < p.D := by linarith [p.large]

def C (a b : ℝ) := if |a-b| < 1/p.D then p.B else p.B⁻¹

lemma cn (a b : ℝ) : 0 ≤ p.C a b := by
  have := p.pos
  unfold C
  split <;> positivity

def shallow : ℕ → Tree → ℝ
  | 0, _ => p.D
  | h+1, t => p.D + K (shallow h) t

def align : ℕ → Tree → Tree → ℝ
  | 0, _, t => w t
  | h+1, y, t => if w t < p.D then 0 else
      K (fun x => S (kids y) (fun v => p.C (w x / w t) (w v / w y) * align h v x)) t

lemma shallow_ge (h : ℕ) (t : Tree) : p.D ≤ p.shallow h t := by
  induction h generalizing t with
  | zero => exact le_rfl
  | succ h ih =>
    rw [shallow]
    exact le_add_of_nonneg_right (Snn fun x _ => p.dpos.le.trans (ih x))

lemma sn (h : ℕ) (t : Tree) : 0 ≤ p.shallow h t := p.dpos.le.trans (p.shallow_ge h t)
lemma an (h : ℕ) (y t : Tree) : 0 ≤ p.align h y t := by
  induction h generalizing y t with
  | zero => exact (wp t).le
  | succ h ih =>
    rw [align]
    split
    · exact le_rfl
    · exact Snn fun x _ => Snn fun v _ => mul_nonneg (p.cn _ _) (ih v x)

lemma shallow_mean (h n : ℕ) :
    E n (p.shallow h) ≤ p.D * 5^h * H ((n:ℝ)+1) := by
  have hp := p.dpos
  have h1 : 1 ≤ H ((n:ℝ)+1) := by
    have e : 1 ≤ q ((n:ℝ)+1) := by simp [q]
    exact one_le_pow₀ e
  induction h generalizing n with
  | zero =>
    change E n (fun _ => p.D) ≤ _
    rw [Econst,pow_zero,mul_one]
    exact le_mul_of_one_le_right hp.le h1
  | succ h ih =>
    have hk : E n (K (p.shallow h)) ≤
        p.D * 5^h * E n (K (fun t => H (w t))) := by
      have u : E n (K (fun t => p.D * 5^h * H (w t))) =
          p.D * 5^h * E n (K (fun t => H (w t))) := by
        unfold K; simp only [Smul,Emul]
      rw [← u]
      apply le_of_mul_le_mul_left _ (bp n)
      rw [child_law,child_law]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (dp i).le
      rw [Emul, Evalue (n := i) (f := fun t => H (w t)) (c := H ((i:ℝ)+1))
        (fun t ht => by rw [w_of ht])]
      exact ih i (by simpa [H,q] using Hm (by linarith : (1:ℝ) ≤ i+1))
    change E n (fun t => p.D + K (p.shallow h) t) ≤ _
    rw [Eplus,Econst,pow_succ]
    have h₅ := one_le_pow₀ (show (1:ℝ) ≤ 5 by norm_num) (n := h)
    have ha := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h₅ h1) hp.le
    linarith [hk.trans (mul_le_mul_of_nonneg_left (quarter_kids n)
      (show 0 ≤ p.D * 5^h by positivity))]

end Config
end PA
