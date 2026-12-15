import ShellStep

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

/-- Allow arbitrary finite depth, unrelated low and high widths at each
level, and complementation at any level, including the root. -/
inductive Family : ℕ → Rule → Prop
  | nil (f : Rule) : Family 0 f
  | next {m : ℕ} {f : Rule} (l h : ℕ) : Family m f → Family (l+m+h) (layer l m f)
  | rev {n : ℕ} {f : Rule} : Family n f → Family n (flip f)

def value (n : ℕ) (f : Rule) (k : ℤ) : ℝ := 3*(total k f n : ℝ)

lemma reflect (n : ℕ) (f : Rule) (k : ℤ) :
    value n (flip f) k = 6*((k:ℝ)-n)*n^3 + value n f (2*n-k) := by
  unfold value
  rw [total_flip]
  push_cast; ring

lemma zero_left (n : ℕ) (f : Rule) {k : ℤ} (hk : k ≤ 0) : value n f k ≤ 0 := by
  have g : total k f n ≤ 0 := by
    apply sum_nonpos; intro i _
    apply sum_nonpos; intro j _
    have hi : 0 ≤ incoming f n i j := sum_nonneg fun z _ => by unfold bit; split <;> decide
    have ho : 0 ≤ outgoing f n i j := sum_nonneg fun z _ => by unfold bit; split <;> decide
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hk
      (add_nonneg ho hi)).trans (by positivity : 0 ≤ 2* outgoing f n i j * incoming f n i j))
  unfold value
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by exact_mod_cast g)

lemma zero_right (n : ℕ) (f : Rule) {k : ℤ} (hk : 2*(n:ℤ) ≤ k) :
    value n f k ≤ 6*((k:ℝ)-n)*n^3 := by
  have g := zero_left n (flip f) (show 2*(n:ℤ)-k ≤ 0 by omega)
  rw [reflect,show 2*(n:ℤ)-(2*n-k) = k by ring] at g
  push_cast at g
  linarith only [g]

lemma peel (f : Rule) (l m h : ℕ) (k : ℤ) :
    let t := (l:ℝ)+m
    let x := 2*t-k
    value (l+m+h) (layer l m f) k =
      base (t+h) k t + (4*x*m^3-6*(m:ℝ)^4 + value m f (k-2*l) - 2*x*l) := by
  have y := congrArg (Int.cast (R:=ℝ)) (peel_layer k f l m h)
  unfold gain strip3 at y
  push_cast at y
  unfold value base
  dsimp
  linear_combination y

variable {r c u : ℝ} {n : ℕ} {f : Rule}

lemma step (o : Opt r c) (p : Top c u) (l m h : ℕ) (k : ℤ)
    (ih : ∀ j : ℤ, 0 ≤ j → j ≤ 2*m → Safe c (amt c u) m j (value m f j))
    (hk : 0 ≤ k) (hkn : k ≤ 2*((l+m+h:ℕ):ℤ)) :
    Safe c (amt c u) (l+m+h : ℕ) k (value (l+m+h) (layer l m f) k) := by
  rw [peel]
  let t := (l:ℝ)+m
  let x := 2*t-k
  let j := k-2*(l:ℤ)
  have hj : (j:ℝ) = 2*m-x := by unfold j x t; push_cast; ring
  have h₀ : 0 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : (k:ℝ) ≤ 2*(t+h) := by unfold t; exact_mod_cast hkn
  have ht : (m:ℝ) ≤ t := by unfold t; simp
  have hp : 0 ≤ t := by unfold t; positivity
  have hn : t ≤ t+h := by simp
  have hl : (l:ℝ) ≤ (l:ℝ)^3 := by
    rcases Nat.eq_zero_or_pos l with e|e
    · simp [e]
    have q : (1:ℝ) ≤ l := by exact_mod_cast e
    nlinarith [mul_nonneg (sub_nonneg.mpr q) (show 0 ≤ (l:ℝ)^2+l by positivity)]
  push_cast only [Nat.cast_add]
  change Safe _ _ (t+h) k (base (t+h) k t +
    (4*x*m^3-6*(m:ℝ)^4+value m f j-2*x*l))
  rcases le_or_gt x 0 with a|a
  · have j₀ : 2*(m:ℤ) ≤ j := by exact_mod_cast (show 2*(m:ℝ) ≤ j by linarith)
    have g := zero_right m f j₀
    rw [hj] at g
    have y : 0 ≤ t^3 - m^3 - l := by
      unfold t
      linarith only [hl,show 0 ≤ (l:ℝ)*m^2 by positivity,show 0 ≤ (l:ℝ)^2*m by positivity]
    apply safe_neg o p h₀ h₁ hp hn (show 2*t ≤ k by unfold x at a; linarith)
    change _ ≤ -2*x*t^3
    linarith only [g,mul_nonpos_of_nonpos_of_nonneg a y]
  have z := residual_pos o p (Nat.cast_nonneg m) ht a.le
    (show x ≤ 2*t by unfold x; linarith)
    (v:=value m f j)
    (fun e => zero_left m f (by exact_mod_cast (show (j:ℝ) ≤ 0 by linarith)))
    (fun e => by
      rw [←hj]
      exact ih j (by exact_mod_cast (show 0 ≤ (j:ℝ) by linarith))
        (by exact_mod_cast (show (j:ℝ) ≤ 2*m by linarith)))
  dsimp only at z
  rw [show t-(m:ℝ)=(l:ℝ) by unfold t; ring] at z
  unfold x at *
  exact safe_pos o p (by linarith) h₀ h₁ hp hn (by linarith) z.1
    (fun he => z.2.1 (by linarith)) z.2.2

theorem shield (o : Opt r c) (p : Top c u) (g : Family n f)
    (k : ℤ) (hk : 0 ≤ k) (hkn : k ≤ 2*n) :
    Safe c (amt c u) n k (value n f k) := by
  induction g generalizing k with
  | nil f =>
    have e : k = 0 := by omega
    simp [e,value,total,Safe.zero]
  | next l h _ ih => exact step o p l _ h k ih hk hkn
  | @rev n f _ ih =>
    rw [reflect]
    apply Safe.reflect
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
      using ih (2*n-k) (by omega) (by omega)

theorem ceiling (o : Opt r c) (p : Top c u) (g : Family n f) :
    (literal f n:ℝ) ≤ rate c u*n^4 := by
  have e := (shield o p g n (by omega) (by omega)).close
  rw [count_formula]
  change (total n f n:ℝ) ≤ _
  simp only [value,near,amt,Int.cast_natCast,sub_self,abs_zero] at e
  linarith only [e]

end
end NestedCut.Unequal.Sharp
