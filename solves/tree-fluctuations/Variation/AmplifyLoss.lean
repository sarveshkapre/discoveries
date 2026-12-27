import Variation.CentreCuts
import Variation.EndCuts

/-!
# One step in amplifying a small failure probability

For central cuts the normalized error is small because both independent
parts have to fail. At the two ends it is small because the set of
orders is short. The two orders of choice of constants are important.
-/

noncomputable section
namespace Variation
open Variation.Tree
variable {s p n B : ℕ} {z C : ℝ}

theorem split_loss (s : ℕ) (z : ℝ) {t u : Tree} (a : t.order = n)
    (b : u.order = n) (hn : 2 ≤ n) :
    n * lost z t u ≤ n * middle s z t u + ends s z t u + ends s z u t := by
  have f := ends_nonneg s z t u
  have g := ends_nonneg s z u t
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (middle_nonneg s z t u)
  by_cases r : splittable s t
  · by_cases q : splittable s u
    · exact (mul_le_mul_of_nonneg_left (middle_cover r q z) (by positivity)).trans
        ((le_add_of_nonneg_right f).trans (le_add_of_nonneg_right g))
    have w := ends_cover (s := s) (b.symm ▸ hn)
      (fun x y k p => lt_of_not_ge fun e => q ⟨x,y,k,p,e⟩) z t
    rw [b, lost, R_symm] at w
    exact w.trans (le_add_of_nonneg_left (add_nonneg h f))
  have w := ends_cover (s := s) (a.symm ▸ hn)
    (fun x y k p => lt_of_not_ge fun e => r ⟨x,y,k,p,e⟩) z u
  rw [a] at w
  exact w.trans ((le_add_of_nonneg_left h).trans (le_add_of_nonneg_right g))

theorem loss_step (e : lowBudget p n z C) (hc : 1 ≤ C)
    (hs : 0 < s) (h : 2*s ≤ n) :
    n * loss z n n ≤ n * (n*n*(loss z s s/s)^2) +
      4 * (s*((2:ℝ)^p*C/n^p) + s*(childFee p*C/n^p)) := by
  have w : pair n n (fun t u => (n:ℝ) * lost z t u) ≤ pair n n
      (fun t u => n * middle s z t u + ends s z t u + ends s z u t) :=
    pair.mono fun _ _ a b => split_loss s z a b (by omega)
  rw [pair.mul,pair.add,pair.add,pair.mul,pair.swap n n (fun t u => ends s z u t)] at w
  change (n:ℝ)*loss z n n ≤ n*pair n n (middle s z) +
    pair n n (ends s z) + pair n n (ends s z) at w
  linarith only [w,ends_bound e hc h (by omega),
    mul_le_mul_of_nonneg_left (middle_bound hs z n) (Nat.cast_nonneg (α := ℝ) n)]

def initialError (p B : ℕ) : ℝ := 1 / (2*(2*(B:ℝ))^2*(2*B)^p)

theorem initialError_pos (p : ℕ) (hb : 0 < B) : 0 < initialError p B := by
  unfold initialError
  positivity

private theorem absorb_centre (e : lowBudget p n z C) (hs : 0 < s) (hn : s < n)
    (hb : 2 ≤ B) (w : n ≤ 2*B*s) (q : loss z s s ≤ initialError p B) :
    (n:ℝ)^p * (n*n*(loss z s s / s)^2) ≤ C/2 := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hs.trans hn
  have l := loss_nonneg z s s
  have u := shrink (e s hs hn) l w
  rw [Nat.cast_mul,Nat.cast_ofNat] at u
  have v : (n:ℝ)/s ≤ 2*B := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast w)
  have r := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v 2)
    (show 0 ≤ loss z s s by exact l)
  have a := mul_le_mul r u (by positivity) (by positivity)
  have hc := le_trans (by positivity : (0:ℝ) ≤ (s:ℝ)^p*loss z s s) (e s hs hn)
  have y := mul_le_mul_of_nonneg_right q (show 0 ≤ (2*(B:ℝ))^2 * ((2*B)^p*C) by positivity)
  have b : 0 < B := by omega
  have v : initialError p B * ((2*(B:ℝ))^2*((2*B)^p*C)) = C/2 := by
    unfold initialError
    field_simp
  rw [v] at y
  rw [div_pow,div_eq_mul_inv] at a
  rw [div_pow,div_eq_mul_inv]
  linarith only [a,y]

theorem amplify_loss (e : lowBudget p n z C) (hc : 1 ≤ C)
    (hb : 2 ≤ B) (big : 8 * ((2:ℝ)^p + childFee p) ≤ B)
    (hs : 0 < s) (a : B*s ≤ n) (w : n ≤ 2*B*s)
    (q : loss z s s ≤ initialError p B) :
    (n:ℝ)^p * loss z n n ≤ C := by
  have h : 2*s ≤ n := (Nat.mul_le_mul_right _ hb).trans a
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have c := absorb_centre e hs (by omega) hb w q
  have t := mul_le_mul_of_nonneg_right (loss_step e hc hs h) (by positivity : (0:ℝ) ≤ n^p)
  have v := (mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) s)).trans
    (by exact_mod_cast a : (B:ℝ)*s ≤ n)
  have r := mul_le_mul_of_nonneg_right v (zero_le_one.trans hc)
  apply le_of_mul_le_mul_left _ pn
  have k : (s:ℝ)*(2^p*C/n^p) * n^p = s*(2^p*C) := by field_simp
  have l : (s:ℝ)*(childFee p*C/n^p) * n^p = s*(childFee p*C) := by field_simp
  rw [add_mul,mul_assoc (4:ℝ),add_mul,k,l] at t
  linarith only [r,t,mul_le_mul_of_nonneg_left c pn.le]

end Variation
