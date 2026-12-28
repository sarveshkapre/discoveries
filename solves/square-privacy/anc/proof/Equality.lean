import Multiplier
import Sufficient

/-! Recover the signs of the two extreme levels from pairing modulo four. -/

noncomputable section
namespace WeakPrivacy.Square
open Finset
open scoped Classical

variable {G : Type*} [Fintype G] [AddCommGroup G] {F : G → G} {r : ℤ} {f : G → ℤ}

lemma sign_mod_four (h : Planar F) (ho : Odd r) (hc : (Fintype.card G : ℤ) = r^2)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (u : G) :
    (4:ℤ) ∣ (∑ x, f (u + (F x + F x))) - f u := by
  let d := fun x => (f (u + (F x + F x)) : ZMod 4) - f u
  have he (x : G) : F (-x) = F x := by simpa [h.zero] using h.pair 0 x
  have hz : ∑ x, d x = 0 := by
    refine sum_involution (fun x _ => -x) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => neg_neg _)
    · intro x _
      simp only [d, he]
      rcases hf (u + (F x + F x)) with hx|hx <;>
        rcases hf u with hu|hu <;> rw [hx,hu] <;> decide
    · intro x _ hn eq
      have hx : x = 0 := h.double.injective (by
        rw [zero_add, ← eq_neg_iff_add_eq_zero]; exact eq.symm
        )
      simp [hx,d,h.zero] at hn
  have hq : (Fintype.card G : ZMod 4) = 1 := by
    have ht : (Fintype.card G : ZMod 4) = (r : ZMod 4)^2 := by
      simpa only [Int.cast_natCast, Int.cast_pow] using congrArg (fun z : ℤ => (z : ZMod 4)) hc
    obtain ⟨a,ha⟩ := ho
    rw [ht,ha]
    push_cast
    have H : ∀ x : ZMod 4, (2*x+1)^2 = 1 := by decide
    exact H _
  change ((4 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold d at hz
  rw [sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,hq,one_mul] at hz
  push_cast
  exact hz

private lemma restrict_count {s z : ℤ} (hr : 3 ≤ r)
    (hz : z = 1 ∨ z = -1) (hd : 4 ∣ s-z)
    (hc : Cap (target r) (s/(r:ℝ)^2) (1/(r:ℝ))) :
    -1 ≤ s ∧ s ≤ 2*r-1 := by
  have hr₃ : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < target r := by linarith [target_gt hr₃]
  have hu := (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le).trans hc
  have hl := (mul_le_mul_of_nonneg_left (neg_le_abs _) hp.le).trans hc
  unfold target at hu hl
  field_simp at hu hl
  have h₁ : (-1:ℝ) ≤ s := by
    apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)*(r-1) by nlinarith)
    linarith only [hl]
  have h₂ : (s : ℝ) < 2*r+1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (r:ℝ)^2-r+2 by nlinarith)
    linarith only [hu,hr₃]
  have hs : s < 2*r+1 := by exact_mod_cast h₂
  obtain ⟨j,hj⟩ := hd
  exact ⟨by exact_mod_cast h₁,by omega⟩

omit [AddCommGroup G] in
private lemma saturation {x : G → ℝ} {a d : ℝ}
    (hb : ∀ i, -d ≤ x i ∧ x i ≤ a)
    (hm : ∑ i, x i = 0) (hv : ∑ i, x i ^ 2 = Fintype.card G * (a*d))
    (u : G) : x u = a ∨ x u = -d := by
  have hn (i : G) (_ : i ∈ univ) : 0 ≤ a*d + (a-d)*x i - x i^2 := by
    obtain ⟨hl,hu⟩ := hb i
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have hs : ∑ i, (a*d + (a-d)*x i - x i^2) = 0 := by
    rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, hm, hv, card_univ,
      nsmul_eq_mul, mul_zero, add_zero, sub_self]
  have he := (sum_eq_zero_iff_of_nonneg hn).mp hs u (mem_univ _)
  have hp : (a-x u)*(d+x u) = 0 := by linarith only [he]
  rcases mul_eq_zero.mp hp with h|h
  · left; linarith
  · right; linarith

/-- Attaining the limiting target forces the signed translate-sum equation. -/
theorem forced_eigen (h : Planar F) (hr : 3 ≤ r) (ho : Odd r)
    (hc : (Fintype.card G : ℤ) = r^2) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hm : av (fun x => (f x : ℝ)) = 1/(r:ℝ))
    (hl : ∀ u, Cap (target r) (blur F (fun x => (f x : ℝ)) u) (1/(r:ℝ))) :
    Eigen (fun x => F x + F x) (fun x => r*f x-1) r := by
  let H := fun x => F x + F x
  have hp (a : G) (ha : a ≠ 0) : Function.Bijective (fun t => H (t+a) - H t) := by
    convert h.double.comp (h.diff a ha) using 1
    ext t
    simp only [H, Function.comp_apply]
    abel
  have hr₃ : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : (Fintype.card G : ℝ) = (r : ℝ)^2 := by exact_mod_cast hc
  have hs : ∑ x, (f x : ℝ) = Fintype.card G * (1/(r:ℝ)) := by rw [← hm, ← sum_av]
  have ht : ∑ x, f x = r := by
    rw [hq] at hs
    have e : ∑ x, (f x : ℝ) = r := hs.trans (by field_simp)
    exact_mod_cast e
  obtain ⟨hz,hv⟩ := excess_moments H hp f hf hs
  have hv' : ∑ u, (excess H f u : ℝ)^2 = Fintype.card G * (((r:ℝ)-1)*(r+1)) := by
    rw [hv,hq]
    field_simp
    ring
  have bounds (u : G) : -((r:ℝ)+1) ≤ (excess H f u : ℝ) ∧
      (excess H f u : ℝ) ≤ r-1 := by
    have cap : Cap (target r) (((∑ x, f (u + H x) : ℤ) : ℝ)/(r:ℝ)^2) (1/(r:ℝ)) := by
      rw [← hq, Int.cast_sum]
      exact hl u
    have hb := restrict_count hr (hf u) (sign_mod_four h ho hc hf u) cap
    change -1 ≤ ∑ x, f (u+H x) ∧ (∑ x, f (u+H x)) ≤ 2*r-1 at hb
    rw [excess,sum_sub_distrib,ht]
    exact_mod_cast (show -(r+1) ≤ (∑ x, f (u+H x))-r ∧
      (∑ x, f (u+H x))-r ≤ r-1 by omega)
  intro u
  have he := saturation bounds hz hv' u
  have hi : excess H f u = r-1 ∨ excess H f u = -(r+1) := by exact_mod_cast he
  rw [excess,sum_sub_distrib,ht] at hi
  have hd : 4 ∣ (∑ x, f (u+H x)) - f u := sign_mod_four h ho hc hf u
  obtain ⟨j,hj⟩ := hd
  have hu := hf u
  have key : ∑ x, f (u+H x) = r*f u + r - 1 := by
    obtain ⟨a,ha⟩ := ho
    rcases hu with hk|hk <;> rw [hk] <;> simp only [mul_one, mul_neg] <;> omega
  change ∑ x, (r*f (u+H x)-1) = _
  rw [sum_sub_distrib, ← mul_sum, key, sum_const,card_univ,nsmul_eq_mul,hc]
  ring

end WeakPrivacy.Square
