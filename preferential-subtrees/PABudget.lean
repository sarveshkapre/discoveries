module

public import PATop
public import PAAll

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
def L : ℝ := 40^4
lemma L1 : 1 < L := by norm_num [L]
lemma Lp : 0 < L := by linarith [L1]

namespace Config
variable (p : Config)

lemma first {n : ℝ} (h : ℕ) (hn : L^h ≤ n) :
    20^h * H n ≤ n * p.θ^h := by
  have l := Lp
  have positive : 0 ≤ n := le_trans (by positivity) hn
  have h₁ : 40^h ≤ q n := by
    have e := qm hn
    unfold L at e
    rw [← pow_mul,mul_comm 4 h,pow_mul] at e
    have f : q (((40:ℝ)^h)^4) = 40^h := by
      unfold q
      rw [show (4:ℕ)=2*2 by rfl,pow_mul,sqrt_sq (sq_nonneg _),sqrt_sq (by positivity)]
    rwa [f] at e
  have h₂ : 20^h ≤ q n * p.θ^h := by
    have a := mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num) p.theta.1 h)
      (by positivity) (qn n)
    rw [← mul_pow,show (40:ℝ)*(1/2)=20 by norm_num] at a
    exact a
  unfold H
  refine le_trans (mul_le_mul_of_nonneg_right h₂ (pow_nonneg (qn n) 3)) ?_
  rw [show q n*p.θ^h*q n^3=q n^4*p.θ^h by ring,q4 positive]

lemma second (hb : 4*L^3 ≤ p.B) {n : ℝ} (h : ℕ) (hn : n ≤ L^(h+1)) (hp : 0 ≤ n) :
    (2/p.B)^h * n^3 ≤ L^3 * p.θ^h := by
  have hl := Lp
  have bp' := p.pos
  have e : 2/p.B * L^3 ≤ p.θ := by
    apply le_trans _ p.theta.1
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ bp').mpr
    linarith
  calc
    _ ≤ (2/p.B)^h * (L^(h+1))^3 := by gcongr
    _ = L^3 * (2/p.B * L^3)^h := by
      rw [pow_succ L h,mul_pow,mul_pow,← pow_mul L,← pow_mul L,mul_comm h 3]
      ring
    _ ≤ _ := by gcongr

def A := p.D + 2 * L^3
lemma Ap : 0 < p.A := by unfold A; have := p.dpos; have := Lp; positivity

lemma cost_mean {n : ℕ} (h : ℕ) {g : Tree} (hn : (n:ℝ)+1 ≤ w g) :
    E n (p.cost h g) ≤ (20^h * p.D * H (w g) + (2/p.B)^h * 2 * w g^4) * ((n:ℝ)+1)^2 := by
  let m := (n:ℝ)+1
  have hm : 1 ≤ m := by unfold m; linarith
  have hp := p.dpos
  have bp' := p.pos
  have gp := wp g
  have e : E n (p.cost h g) =
      (2^h * m)^2 * E n (p.shallow h) +
      w g ^ 2 * S (options g) (fun v => E n (p.align h v)) := by
    rw [← Emul,← ES n (options g) (fun t v => p.align h v t),← Emul,← Eplus]
    apply Econgr
    intro t ht
    unfold cost
    rw [w_of ht]
  rw [e,add_mul]
  apply add_le_add
  · have u := (p.shallow_mean h n).trans
      (mul_le_mul_of_nonneg_left (Hm hn) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left u (sq_nonneg (2^h*m)))
    apply le_of_eq
    change _ = _ * m^2
    rw [mul_pow,← pow_mul,mul_comm h 2,pow_mul,show (20:ℝ)=2^2*5 by norm_num,mul_pow]
    ring
  · have u : S (options g) (fun v => E n (p.align h v)) ≤
        S (options g) (fun v => m * ((2/p.B)^h * w v)) :=
      Smono fun v _ => p.align_mean h v n
    rw [Smul,Smul] at u
    have v := u.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (option_sum g) (by positivity)) (by unfold m; positivity))
    refine le_trans (mul_le_mul_of_nonneg_left v (sq_nonneg _)) ?_
    change _ ≤ _ * m^2
    have w₁ : m ≤ m^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left w₁
      (show 0 ≤ (2/p.B)^h * 2 * w g^4 by positivity)]

theorem expectation (hb : 4*L^3 ≤ p.B) (h : ℕ) {g : Tree} (lo : L^h ≤ w g)
    (hi : w g ≤ L^(h+1)) {n : ℕ} (hn : (n:ℝ)+1 ≤ w g) :
    E n (p.excess h g) ≤ 2 * p.A * w g^3 * p.θ^h := by
  have hp := p.Ap
  have gp := wp g
  have ht := p.tp
  have u : E n (p.excess h g) ≤ 2 * (p.A * w g * p.θ^h) * ((n:ℝ)+1)^2 := by
    apply every_start (by positivity)
    intro i he
    have a : (i:ℝ)+1 ≤ w g := by exact le_trans (by exact_mod_cast Nat.add_le_add_right he 1) hn
    refine le_trans (p.cost_mean h a) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold A
    linarith only [mul_le_mul_of_nonneg_left (p.first h lo) p.dpos.le,
      mul_le_mul_of_nonneg_right (p.second hb h hi gp.le) gp.le]
  refine le_trans u ?_
  have v := pow_le_pow_left₀ (by positivity) hn 2
  linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ 2 * p.A * w g * p.θ^h by positivity)]
end Config
end PA
