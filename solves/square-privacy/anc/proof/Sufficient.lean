import Rank

/-! Exact finite-size privacy from the centered eigenfunction condition. -/
noncomputable section
namespace WeakPrivacy.Square
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] {F : G → G}
variable {K : Type*} [Field K] [Module K G]

/-- Optimal likelihood ratio, with larger values meaning greater privacy. -/
def optimum (r : ℝ) := (r-1)^2 / (r^2+1)

lemma target_gt {r : ℝ} (hr : 3 ≤ r) : 1 < target r := by
  unfold target
  linarith [show 0 < 1/r by positivity]

lemma optimum_eq {r : ℝ} (hr : 3 ≤ r) :
    optimum r = (target r - 1) / (target r + 1) := by
  have h : 0 < target r + 1 := by linarith [target_gt hr]
  rw [eq_div_iff h.ne']
  unfold target optimum
  field_simp
  ring

def low (r : ℝ) := -1/r^2
def high (r : ℝ) := (2*r-1)/r^2

lemma levels (h : Planar F) {r : ℝ} (hr : 3 ≤ r)
    (h₂ : (2:K) ≠ 0) {f : G → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (he : Scaled K F (fun i => f i - 1/r) r) {k : ℕ} (z : Fin k → G) :
    localMean F f z = low r ∨ localMean F f z = high r := by
  obtain ⟨x,hx⟩ := h.double.surjective (-(∑ i, z i))
  change x+x = _ at hx
  rw [local_eq, ← hx, table_one h]
  let u := (∑ i, F (z i)) + (F x + F x)
  have hh : blur F f u - 1/r = 1/r * (f u - 1/r) := by
    simpa only [blur, two_smul K, av_sub, av_const] using he 2 h₂ u
  change blur F f u = _ ∨ blur F f u = _
  rcases hf u with hfu|hfu
  · right
    rw [hfu] at hh
    rw [sub_eq_iff_eq_add.mp hh, high]
    field_simp
    ring
  · left
    rw [hfu] at hh
    rw [sub_eq_iff_eq_add.mp hh, low]
    field_simp
    ring

lemma bias_rank (h : Planar F) (hq : QuadraticOver K F)
    {r : ℝ} (hc : (Fintype.card G : ℝ) = r^2)
    {f : G → ℝ} (hm : av f = 1/r) (he : Scaled K F (fun i => f i - 1/r) r)
    (k : ℕ) :
    table F f (k+1) 0 0 =
      (1/r)^(if ((k+1:ℕ):K)+1 = 0 then k else k+1) * (f 0 - 1/r) + 1/r := by
  have hg : av (fun i => f i - 1/r) = 0 := by rw [av_sub, av_const, hm, sub_self]
  have hh := rank_formula h hq hc he hg (k+1) 0 0
  unfold table at hh ⊢
  rw [av_sub, av_const] at hh
  rw [sub_eq_iff_eq_add.mp hh]
  simp only [h.zero, smul_zero, add_zero, ↓reduceIte, Nat.add_sub_cancel]
  split <;> rfl

private lemma rank_interval {r : ℝ} (hr : 3 ≤ r) {j : ℕ} (hj : 1 ≤ j) :
    let t := (1/r)^j * (-1-1/r) + 1/r
    t = low r ∨ (r^2-r-1)/r^3 ≤ t ∧ t ≤ 1/r := by
  intro t
  rcases eq_or_lt_of_le hj with he|hlt
  · left
    unfold t low
    rw [← he]
    field_simp
    ring
  · right
    have h₁ : 0 < 1/r := by positivity
    have h₂ : 1/r ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < r)]; linarith
    have hp := pow_le_pow_of_le_one h₁.le h₂ (show 2 ≤ j by omega)
    have hv : (1/r)^2 * (-1-1/r) + 1/r = (r^2-r-1)/r^3 := by field_simp; ring
    rw [← hv]
    unfold t
    have hn : -1 - 1/r ≤ 0 := by linarith
    constructor
    · linarith [mul_le_mul_of_nonpos_right hp hn]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h₁.le j) hn]

private lemma eq_bottom {U : Type*} [Fintype U] [Nonempty U] {g : U → ℝ} {c : ℝ}
    (hg : ∀ x, c ≤ g x) (h : av g = c) (u : U) : g u = c := by
  by_contra hn
  have ht := sum_lt_sum (s := univ) (f := fun _ => c) (g := g)
    (fun i _ => hg i) ⟨u,mem_univ _,lt_of_le_of_ne (hg u) (Ne.symm hn)⟩
  rw [sum_const, card_univ, nsmul_eq_mul, sum_av g, h] at ht
  exact (lt_irrefl _ ht)

/-- Strict slack at every finite size, including the singular ranks. -/
theorem strict_bounds (h : Planar F) (hq : QuadraticOver K F)
    (h₂ : (2:K) ≠ 0) {r : ℝ} (hr : 3 ≤ r) (hc : (Fintype.card G : ℝ) = r^2)
    {f : G → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) (hm : av f = 1/r)
    (he : Scaled K F (fun i => f i - 1/r) r) (hz : f 0 = -1) (k : ℕ) :
    |table F f (k+1) 0 0| < 1 ∧ ∀ z : Fin k → G,
      target r * |localMean F f z - table F f (k+1) 0 0| <
        1 - table F f (k+1) 0 0 * localMean F f z := by
  have hlow : -1 < low r := by unfold low; field_simp; nlinarith
  have hl : low r < 0 := by unfold low; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hh : 1/r < high r := by unfold high; field_simp; linarith
  have hi : 1/r < 1 := by field_simp; linarith
  have hp : 0 < 1/r := by positivity
  have hlevels := fun z : Fin k → G => levels h hr h₂ hf he z
  have heq := bias_rank h hq hc hm he k
  rw [hz] at heq
  have hj : 1 ≤ (if ((k+1:ℕ):K)+1 = 0 then k else k+1) := by
    cases k with
    | zero => simp [one_add_one_eq_two, h₂]
    | succ => split <;> omega
  have H := rank_interval hr hj
  dsimp only at H
  rw [← heq] at H
  rcases H with hs|⟨hs,ht⟩
  · rw [hs]
    refine ⟨abs_lt.mpr ⟨hlow,by linarith⟩, fun z => ?_⟩
    rw [marginal] at hs
    have hu : ∀ x : Fin k → G, low r ≤ localMean F f x := by
      intro x
      rcases hlevels x with hx|hx <;> linarith
    rw [eq_bottom hu hs z]
    simp only [sub_self, abs_zero, mul_zero]
    nlinarith
  · have hs₀ : 0 < (r^2-r-1)/r^3 := div_pos (by nlinarith) (by positivity)
    refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,fun z => ?_⟩
    obtain ⟨ha,hb,hext⟩ := construction_bounds hr hs ht
    rcases hlevels z with hx|hx
    · rw [hx, abs_of_neg (by linarith), neg_sub, mul_comm _ (low r)]
      refine lt_of_le_of_ne hb fun eq => ?_
      have heq' := hext.mp eq
      rw [heq] at heq'
      have hneg : -1-1/r < 0 := by linarith
      have hlt : (1/r)^(if ((k+1:ℕ):K)+1 = 0 then k else k+1) * (-1-1/r) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      linarith
    · rw [hx, abs_of_pos (by linarith), mul_comm _ (high r)]
      exact ha

/-- Every maximal view has the target privacy, including the singular ranks. -/
theorem sufficient (h : Planar F) (hq : QuadraticOver K F)
    (h₂ : (2:K) ≠ 0) {r : ℝ} (hr : 3 ≤ r) (hc : (Fintype.card G : ℝ) = r^2)
    {f : G → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) (hm : av f = 1/r)
    (he : Scaled K F (fun i => f i - 1/r) r) (hz : f 0 = -1) (k : ℕ) :
    PrivateAt F f k (optimum r) := by
  rw [optimum_eq hr, private_iff (target_gt hr)]
  obtain ⟨ht,hs⟩ := strict_bounds h hq h₂ hr hc hf hm he hz k
  exact ⟨ht,fun z => (hs z).le⟩

end WeakPrivacy.Square
