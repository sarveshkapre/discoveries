import Mathlib

/-! A finite mixture for splitting a slot. The support condition is
part of the statement. Every mixture is built from points by splits,
with no requirements about the numerical representation of real weights. -/
namespace CoverPowers

variable {A : Type}

inductive Mix (P : A → Prop) : ((A → ℝ) → ℝ) → Prop
  | pure (s : A) (hs : P s) : Mix P (fun f => f s)
  | join {E F} (e : Mix P E) (f : Mix P F) {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1) :
    Mix P (fun g => u * E g + (1-u) * F g)

variable {P Q : A → Prop} {E : (A → ℝ) → ℝ}

theorem Mix.const (e : Mix P E) (v : ℝ) : E (fun _ => v) = v := by
  induction e with
  | pure => rfl
  | join _ _ _ _ ih jh => simp only [ih,jh]; ring

theorem Mix.add (e : Mix P E) (f g : A → ℝ) :
    E (fun s => f s + g s) = E f + E g := by
  induction e with
  | pure => rfl
  | join _ _ _ _ ih jh => simp only [ih,jh]; ring

theorem Mix.scale (e : Mix P E) (u : ℝ) (f : A → ℝ) :
    E (fun s => u*f s) = u * E f := by
  induction e with
  | pure => rfl
  | join _ _ _ _ ih jh => simp only [ih,jh]; ring

theorem Mix.mono (e : Mix P E) {f g : A → ℝ}
    (h : ∀ s, P s → f s ≤ g s) : E f ≤ E g := by
  induction e with
  | pure s hs => exact h s hs
  | join _ _ hx hy ih jh =>
    exact add_le_add (mul_le_mul_of_nonneg_left ih hx)
      (mul_le_mul_of_nonneg_left jh (sub_nonneg.mpr hy))

theorem Mix.congr (e : Mix P E) {f g : A → ℝ}
    (h : ∀ s, P s → f s = g s) : E f = E g :=
  le_antisymm (e.mono fun s hs => (h s hs).le) (e.mono fun s hs => (h s hs).ge)

theorem Mix.sum (e : Mix P E) {ι : Type} (I : Finset ι) (f : ι → A → ℝ) :
    E (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, E (f i) := by
  induction e with
  | pure => rfl
  | join _ _ _ _ ih jh =>
    simp only [ih,jh,Finset.mul_sum,Finset.mul_sum,Finset.sum_add_distrib]

theorem Mix.move (e : Mix P E) (g : A → A) (h : ∀ s, P s → Q (g s)) :
    Mix Q (fun f => E (fun s => f (g s))) := by
  induction e with
  | pure s hs => exact .pure _ (h s hs)
  | join _ _ lo hi ih jh => exact .join ih jh lo hi

theorem Mix.witness (e : Mix P E) (f : A → ℝ) : ∃ s, P s ∧ E f ≤ f s := by
  induction e with
  | pure s hs => exact ⟨s,hs,le_rfl⟩
  | @join E F _ _ u lo hi ih jh =>
    rcases le_total (E f) (F f) with h|h
    · obtain ⟨s,hs,hh⟩ := jh
      exact ⟨s,hs,by nlinarith⟩
    · obtain ⟨s,hs,hh⟩ := ih
      exact ⟨s,hs,by nlinarith⟩

theorem trim {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u*y = x := by
  by_cases hz : y = 0
  · exact ⟨0,le_rfl,by norm_num,by linarith⟩
  have hy : 0 < y := lt_of_le_of_ne (hx.trans h) (Ne.symm hz)
  exact ⟨x/y,div_nonneg hx hy.le,(div_le_one hy).mpr h,div_mul_cancel₀ _ hz⟩

end CoverPowers
#print axioms CoverPowers.Mix.witness
#print axioms CoverPowers.Mix.move
#print axioms CoverPowers.Mix.sum
#print axioms CoverPowers.trim
