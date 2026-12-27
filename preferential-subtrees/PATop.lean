module

public import PARoot
public import PAGraph

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
lemma fringe_le {x t : Tree} (hx : x ∈ fringes t) : w x ≤ w t := by
  induction t generalizing x with
  | tip => simp [fringes,proper] at hx; exact le_of_eq (congrArg w hx)
  | fork s t ih ig =>
    change x ∈ fork s t :: ((s::proper s) ++ proper t) at hx
    rcases List.mem_cons.mp hx with rfl|a
    · exact le_rfl
    rw [wfork]
    rcases List.mem_append.mp a with u|v
    · exact (ih u).trans (le_add_of_nonneg_right (wp t).le)
    · exact (ig (List.mem_cons_of_mem t v)).trans (le_add_of_nonneg_left (wp s).le)

namespace Config
variable (p : Config)

def cost (h : ℕ) (g x : Tree) :=
  (2^h * w x)^2 * p.shallow h x + w g ^ 2 * S (options g) (fun y => p.align h y x)

def excess (h : ℕ) (g x : Tree) := total (p.cost h g) x

lemma cost_nn (h : ℕ) (g x : Tree) : 0 ≤ p.cost h g x :=
  add_nonneg (mul_nonneg (sq_nonneg _) (p.sn _ _))
    (mul_nonneg (sq_nonneg _) (Snn fun _ _ => p.an _ _ _))

lemma excess_nn (h : ℕ) (g x : Tree) : 0 ≤ p.excess h g x := Snn fun _ _ => p.cost_nn _ _ _

lemma top (h : ℕ) {g t x y : Tree} {z : ℕ} (ht : w t ≤ w g)
    (hx : x ∈ fringes t) (hy : y ∈ options g) (m : Match x (kids y) z) :
    (z:ℝ) * w g ^ 2 ≤ w g ^ 3 * p.θ^h + p.excess h g t := by
  have hg := wp g
  have tp := p.tp
  have e := (fringe_le hx).trans ht
  by_cases u : 2^h * w x ≤ w g
  · have a : w x ≤ w g * p.θ^h := by
      have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (show (0:ℝ) ≤ 1/2 by norm_num) p.theta.1 h) hg.le
      have c : w x ≤ w g * ((1:ℝ)/2)^h := by
        rw [div_pow,one_pow,← div_eq_mul_one_div]
        exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
      exact c.trans b
    linarith only [mul_le_mul_of_nonneg_right ((sizes m).1.trans a) (sq_nonneg (w g)),
      p.excess_nn h g t]
  have a : √(w x*w y) ≤ w g := Real.sqrt_le_iff.mpr ⟨hg.le,by
    rw [sq]; exact mul_le_mul e (option_size hy) (wp _).le hg.le⟩
  have b := p.root h 0 m
  simp only [zpow_zero,one_mul] at b
  have c := Sto (f := fun v => p.align h v x) hy (fun _ _ => p.an _ _ _)
  have f := Sto (f := p.cost h g) hx (fun _ _ => p.cost_nn _ _ _)
  have d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le (le_of_not_ge u) 2) (p.sn h x)
  change p.cost h g x ≤ p.excess h g t at f
  unfold cost at f
  linarith only [f,d,mul_le_mul_of_nonneg_right b (sq_nonneg (w g)),
    mul_le_mul_of_nonneg_right c (sq_nonneg (w g)),
    mul_le_mul_of_nonneg_left a (show 0 ≤ p.θ^h*w g^2 by positivity)]

theorem unrooted (h : ℕ) {a b g : Tree} {z : ℕ} (ha : w a ≤ w g) (hb : w b ≤ w g)
    (m : Common (fork a b) g z) :
    (z:ℝ)*w g^2 ≤ 2 * (w g^3 * p.θ^h) + p.excess h g a + p.excess h g b := by
  obtain ⟨x,hx,y,hy,m⟩ := m
  have oy : y ∈ options g := List.mem_flatMap.mpr ⟨y,hy,List.mem_cons_self⟩
  have ta := p.excess_nn h g a
  have tb := p.excess_nn h g b
  have hg := wp g
  have tp := p.tp
  have l : 0 ≤ w g^3 * p.θ^h := by positivity
  change x ∈ fork a b :: (fringes a ++ proper b) at hx
  rcases List.mem_cons.mp hx with rfl|hh
  · rcases m with e | ⟨u,v,s,i,j,eq,r,t,rfl⟩
    · linarith [p.top h (x := b) hb List.mem_cons_self oy e]
    · have os : s ∈ options g := List.mem_flatMap.mpr ⟨y,hy,by simp [eq]⟩
      have sub : (u++v).Sublist (kids y) := by
        rw [eq]; exact (List.Sublist.refl u).append ((List.Sublist.refl v).cons s)
      have h₁ := p.top h (x := a) ha List.mem_cons_self os r
      have h₂ := p.top h (x := b) hb List.mem_cons_self oy (extend t sub)
      rw [Nat.cast_add]
      linarith only [h₁,h₂]
  · rcases List.mem_append.mp hh with u|v
    · linarith [p.top h ha u oy m]
    · linarith [p.top h hb (List.mem_cons_of_mem b v) oy m]
end Config
end PA
