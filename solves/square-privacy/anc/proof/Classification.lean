import Exact
import Equality

/-! Classification for a fixed rule, oriented by putting the larger class first.
The scalar field in the quadratic hypothesis is the prime field. -/
noncomputable section
namespace WeakPrivacy.Square
open Finset Filter
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] {F : G → G} {r : ℤ}
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

omit [Module (ZMod p) G] in
private lemma normalized_eigen {H : G → G} {g : G → ℤ} (hr : 3 ≤ r)
    (hc : (Fintype.card G : ℤ) = r^2)
    (he : Eigen H (fun x => r*g x-1) r) (u : G) :
    (av fun x => (g (u + H x) : ℝ) - 1/r) = 1/(r:ℝ)*((g u : ℝ) - 1/r) := by
  have heq := he u
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hc, mul_one] at heq
  have he' : (r : ℝ) * (∑ x, (g (u + H x) : ℝ)) - (r:ℝ)^2 =
      (r : ℝ) * (r * (g u : ℝ) - 1) := by exact_mod_cast heq
  have hr₃ : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hh : (∑ x, (g (u + H x) : ℝ)) = r*(g u : ℝ) + r - 1 := by
    apply mul_left_cancel₀ (show (r:ℝ) ≠ 0 by linarith)
    linarith only [he']
  rw [av_sub, av_const, av, hh, show (Fintype.card G : ℝ) = (r:ℝ)^2 by exact_mod_cast hc]
  field_simp
  ring

lemma all_scalars {g : G → ℤ} (hr : 3 ≤ r) (hc : (Fintype.card G : ℤ) = r^2)
    (h₂ : (2 : ZMod p) ≠ 0)
    (he : Eigen (fun x => F x+F x) (fun x => r*g x-1) r) :
    Scaled (ZMod p) F (fun i => (g i : ℝ) - 1/r) r := by
  intro c hne u
  have ht := he.scale (c/2) (div_ne_zero hne h₂)
  have h (x : G) : (c/2) • (F x + F x) = c • F x := by
    rw [← two_smul (ZMod p), smul_smul, div_mul_cancel₀ _ h₂]
  simp only [h] at ht
  exact normalized_eigen hr hc ht u

private lemma low_forces {a t : ℝ} (ha : 3 ≤ a)
    (h : Cap (target a) (low a) t) : t ≤ 1/a := by
  have hi : 0 < target a := by linarith [target_gt ha]
  have h₁ := (mul_le_mul_of_nonneg_left (neg_le_abs (low a - t)) hi.le).trans h
  have hl : -1 < low a := by unfold low; field_simp; nlinarith
  have eq : target a * (1/a - low a) = 1 - low a * (1/a) := by
    unfold low target
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < target a + low a by linarith [target_gt ha])
  linarith only [h₁,eq]

lemma orientation (h : Planar F) (hq : QuadraticOver (ZMod p) F)
    (hr : 3 ≤ r) (hc : (Fintype.card G : ℤ) = r^2)
    {g : G → ℤ} (hg : ∀ i, g i = 1 ∨ g i = -1)
    (hm : av (fun i => (g i : ℝ)) = 1/(r:ℝ))
    (he : Eigen (fun x => F x+F x) (fun i => r*g i-1) r)
    (hs : Scaled (ZMod p) F (fun i => (g i : ℝ) - 1/r) r)
    (ha : ∀ k, PrivateAt F (fun i => (g i : ℝ)) k (optimum r)) :
    g 0 = -1 := by
  have hr₃ : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hi : 1/(r:ℝ) < 1 := by field_simp; linarith
  have hcard : (Fintype.card G : ℝ) = (r:ℝ)^2 := by exact_mod_cast hc
  have hneg : ∃ u, g u = -1 := by
    by_contra! hn
    have hg₁ : g = fun _ => 1 := funext fun i => (hg i).resolve_right (hn i)
    simp [hg₁] at hm
    linarith
  obtain ⟨u,hu⟩ := hneg
  have hb : blur F (fun i => (g i : ℝ)) u = low r := by
    have ht := normalized_eigen hr hc he u
    rw [av_sub,av_const,hu,sub_eq_iff_eq_add] at ht
    rw [blur, ht, low]
    push_cast
    field_simp
    ring
  have hq' : 1 < (Fintype.card G : ℝ) := by nlinarith
  obtain ⟨k,z,hz⟩ := (eventually_visible h hq' (fun i => (g i : ℝ)) u).exists
  have ht := ha k
  rw [optimum_eq hr₃, private_iff (target_gt hr₃)] at ht
  have hlow := ht.2 z
  rw [hz,hb] at hlow
  have hle := low_forces hr₃ hlow
  rcases hg 0 with h₁|h₁
  · rw [bias_rank h hq hcard hm hs, h₁, Int.cast_one] at hle
    have ht' : 0 < 1 - 1/(r:ℝ) := by linarith
    exact False.elim ((not_lt_of_ge hle) (lt_add_of_pos_left _ (mul_pos (by positivity) ht')))
  exact h₁

/-- Integer labels avoid rounding in the equality criterion. -/
def label (b : Bool) : ℤ := if b then 1 else -1

/-- Exact classification. The integer equation is the single local eigencondition,
with kernel twice F. It applies to every homogeneous planar quadratic over
the prime field, without assuming the extension-field coordinates of the example. -/
theorem classify (h : Planar F) (hq : QuadraticOver (ZMod p) F) (h₂ : (2:ZMod p) ≠ 0)
    (hr : 3 ≤ r) (ho : Odd r) (hc : (Fintype.card G : ℤ) = r^2)
    (b : G → Bool) (hm : 0 ≤ av (sign ∘ b)) :
    (∀ k, Secure F b k (optimum r)) ↔
    av (sign ∘ b) = 1/(r:ℝ) ∧ b 0 = false ∧
      Eigen (fun x => F x+F x) (fun i => r * label (b i) - 1) r := by
  let g := label ∘ b
  have hg (i : G) : g i = 1 ∨ g i = -1 := by simp [g,label]
  have heq : sign ∘ b = fun i => (g i : ℝ) := by ext; simp [g, label, sign]
  have hr₃ : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hcard : (Fintype.card G : ℝ) = (r:ℝ)^2 := by exact_mod_cast hc
  simp_rw [secure_iff, heq] at *
  constructor
  · intro ha
    have hp := ha
    simp_rw [optimum_eq hr₃] at hp
    have hf := (Eventually.of_forall (f := atTop) hp).frequently
    have hmean := (rigidity hr ho hc h hg (le_refl _) hm hf).2
    have hl := limit_cap h (by nlinarith) (target_gt hr₃) hf
    rw [hmean] at hl
    have he := forced_eigen h hr ho hc hg hmean hl
    have hs := all_scalars hr hc h₂ he
    have hz := orientation h hq hr hc hg hmean he hs ha
    refine ⟨hmean, ?_, he⟩
    cases hx : b 0 <;> simp [g,hx,label] at hz ⊢
  · rintro ⟨hmean,hz,he⟩
    change Eigen (fun x => F x+F x) (fun i => r * g i - 1) r at he
    apply sufficient h hq h₂ hr₃ hcard _ hmean (all_scalars hr hc h₂ he)
    · simp [g,hz,label]
    · intro x
      rcases hg x with e|e <;> simp [e]

end WeakPrivacy.Square
