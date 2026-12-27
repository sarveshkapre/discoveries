module

public import PALoss
public import PAAlign

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
lemma total_frac (t : Tree) (g : ℝ) (hg : 0 ≤ g) :
    S (kids t) (fun x => g * (w x/w t)) ≤ g := by
  rw [Smul,Sdiv,child_size]
  exact mul_le_of_le_one_right hg ((div_le_one (wp t)).mpr (by linarith))

lemma match_sqrt {t y : Tree} {z : ℕ} (m : Match t (kids y) z) :
    (z:ℝ) ≤ √(w t*w y) := by
  have ⟨a,b⟩ := sizes m
  rw [child_size] at b
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul a (by linarith) (by positivity) (wp t).le

namespace Config
variable (p : Config)

theorem root (h : ℕ) (j : ℤ) {t y : Tree} {z : ℕ} (m : Match t (kids y) z) :
    (z:ℝ) ≤ p.shallow h t + p.B^j * p.align h y t + p.θ^j * p.θ^h * √(w t*w y) := by
  induction h generalizing j t y z with
  | zero =>
    have hj := zpow_pos p.pos j
    have ht := zpow_pos p.tp j
    have e := wp t
    rw [pow_zero,mul_one,align]
    rcases le_total 0 j with a|a
    · have l := mul_le_mul_of_nonneg_right (one_le_zpow₀ p.b1 a) e.le
      linarith [(sizes m).1,p.sn 0 t,mul_nonneg ht.le (sqrt_nonneg (w t*w y))]
    · have l := one_le_zpow_of_nonpos₀ p.tp p.theta.2.le a
      linarith [match_sqrt m,p.sn 0 t, mul_pos hj e,
        mul_le_mul_of_nonneg_right l (sqrt_nonneg (w t*w y))]
  | succ h ih =>
    have hb := zpow_pos p.pos j
    have hp := zpow_pos p.tp j
    have ht := p.tp
    let g := p.θ^j * p.θ^(h+1) * √(w t*w y)/2
    have hg : 0 ≤ g := by unfold g; positivity
    by_cases e : w t < p.D
    · rw [align,if_pos e,mul_zero,add_zero]
      have l := (sizes m).1.trans (e.le.trans (p.shallow_ge (h+1) t))
      exact l.trans (le_add_of_nonneg_right (by positivity))
    let a (x : Tree) := p.shallow h x + g*(w x/w t)
    let b (v : Tree) := g*(w v/w y)
    let c (x v : Tree) := p.B^j * (p.C (w x/w t) (w v/w y) * p.align h v x)
    have ha (x) : 0 ≤ a x :=
      add_nonneg (p.sn _ _) (mul_nonneg hg (div_nonneg (wp _).le (wp _).le))
    have hbb (v) : 0 ≤ b v := mul_nonneg hg (div_nonneg (wp _).le (wp _).le)
    have hc (x v) : 0 ≤ c x v := mul_nonneg hb.le (mul_nonneg (p.cn _ _) (p.an _ _ _))
    have pair : ∀ x ∈ kids t, ∀ v ∈ kids y, ∀ k, Match x (kids v) k →
        (k:ℝ) ≤ a x + b v + c x v := by
      intro x hx v hv k r
      have u := ih (p.step (w x/w t) (w v/w y) j) r
      rw [p.factor] at u
      unfold a b c g
      linarith only [u,p.geom_child hx hv j h]
    have l := charge m a b c ha hbb hc pair
    unfold a b c at l
    simp only [Splus,Smul] at l
    have l₁ := total_frac t g hg
    have l₂ := total_frac y g hg
    simp only [Smul] at l₁ l₂
    rw [align,if_neg e,shallow]
    unfold K
    have eg : p.θ^j * p.θ^(h+1) * √(w t*w y) = g + g := by unfold g; ring
    linarith only [p.large,l,l₁,l₂,eg]
end Config
end PA
