module

public import PABudget
public import PASeed

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
/- An unrestricted match exceeding threshold x. The probability below uses
a PA tree on exactly as many vertices as g. -/
open Classical in
def hit (x : ℝ) (g a b : Tree) : ℝ :=
  if ∃ z : ℕ, Common (fork a b) g z ∧ x ≤ (z:ℝ) then 1 else 0

def probability (g : Tree) (x : ℝ) := seed (sz g - 2) (hit x g)

namespace Config
variable (p : Config)
theorem tail (hb : 4*L^3 ≤ p.B) (h : ℕ) {g : Tree} (lo : L^h ≤ w g)
    (hi : w g ≤ L^(h+1)) (size : 2 ≤ sz g) {x : ℝ} (hx : 0 < x) :
    probability g x ≤ ((2 + 4 * p.A) * w g * p.θ^h) / x := by
  apply seed_bound
  intro i j e
  have hg := wp g
  have hp := p.tp
  have hi' : (i:ℝ)+1 ≤ w g := by unfold w; exact_mod_cast (show i+1 ≤ sz g by omega)
  have hj' : (j:ℝ)+1 ≤ w g := by unfold w; exact_mod_cast (show j+1 ≤ sz g by omega)
  have point {a b : Tree} (ha : sz a = i+1) (hb' : sz b = j+1) :
      x*w g^2 * hit x g a b ≤ 2 * (w g^3 * p.θ^h) + p.excess h g a + p.excess h g b := by
    unfold hit
    split
    · rename_i u
      obtain ⟨z,m,r⟩ := u
      rw [mul_one]
      exact (mul_le_mul_of_nonneg_right r (sq_nonneg _)).trans
        (p.unrooted h (by rwa [w_of ha]) (by rwa [w_of hb']) m)
    · rw [mul_zero]
      exact add_nonneg (add_nonneg (by positivity) (p.excess_nn _ _ _)) (p.excess_nn _ _ _)
  have a : E i (fun u => E j (fun v => x*w g^2 * hit x g u v)) ≤
      E i (fun u => E j (fun v => 2 * (w g^3 * p.θ^h) + p.excess h g u + p.excess h g v)) :=
    Emono fun _ ha => Emono fun _ hb' => point ha hb'
  simp only [Emul,Eplus,Econst] at a
  unfold pair
  apply (le_div_iff₀ hx).mpr
  apply le_of_mul_le_mul_right _ (show 0 < w g^2 by positivity)
  linarith only [a,p.expectation hb h lo hi hi',p.expectation hb h lo hi hj']
end Config

def cfg : Config := ⟨4 * L^3,16 * (4 * L^3)^4,by norm_num [L],le_rfl⟩

end PA
