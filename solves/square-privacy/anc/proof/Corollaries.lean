import Classification

/-! Numerically explicit split and the strict finite-size assertion. -/
noncomputable section
namespace WeakPrivacy.Square
open Finset Filter Topology
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] {F : G → G}

/-- Count the larger class directly, including its required orientation. -/
theorem forced_split {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] {r : ℤ}
    (h : Planar F) (hq : QuadraticOver (ZMod p) F) (h₂ : (2:ZMod p) ≠ 0)
    (hr : 3 ≤ r) (ho : Odd r) (hc : (Fintype.card G : ℤ) = r^2)
    (b : G → Bool) (hm : 0 ≤ av (sign ∘ b)) (ha : ∀ k, Secure F b k (optimum r)) :
    2 * ((univ.filter (fun x => b x)).card : ℤ) = r^2 + r ∧ b 0 = false := by
  obtain ⟨he,hz,-⟩ := (classify h hq h₂ hr ho hc b hm).mp ha
  refine ⟨?_,hz⟩
  have hr₃ : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hcard : (Fintype.card G : ℝ) = (r:ℝ)^2 := by exact_mod_cast hc
  have hs : ∑ x, (sign ∘ b) x = (r:ℝ) := by
    rw [sum_av,he,hcard]
    field_simp
  have eq (x : G) : (sign ∘ b) x = 2*(if b x then (1:ℝ) else 0)-1 := by
    cases hb : b x <;> norm_num [Function.comp_apply,hb,sign]
  simp only [eq, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,card_univ,nsmul_eq_mul,
    mul_one,hcard] at hs
  have hh : 2 * ((univ.filter (fun x => b x)).card : ℝ) = (r:ℝ)^2 + r := by linarith
  exact_mod_cast hh

/-- Every individual finite size admits a strictly better constant for this
same rule. Only the infimum across population sizes is sharp. -/
theorem finite_improvement {K : Type*} [Field K] [Module K G]
    (h : Planar F) (hq : QuadraticOver K F) (h₂ : (2:K) ≠ 0)
    {r : ℝ} (hr : 3 ≤ r) (hc : (Fintype.card G : ℝ) = r^2) {b : G → Bool}
    (hm : av (sign ∘ b) = 1/r) (he : Scaled K F (fun i => sign (b i) - 1/r) r)
    (hz : b 0 = false) (k : ℕ) :
    ∃ a, optimum r < a ∧ Secure F b k a := by
  have hf (x : G) : (sign ∘ b) x = 1 ∨ (sign ∘ b) x = -1 := by
    cases e : b x <;> simp [e,sign]
  obtain ⟨ht,hs⟩ := strict_bounds h hq h₂ hr hc hf hm he (by simp [hz,sign]) k
  have near : ∀ᶠ w in 𝓝 (target r), ∀ z : Fin k → G,
      Cap w (localMean F (sign ∘ b) z) (table F (sign ∘ b) (k+1) 0 0) := by
    apply eventually_all.mpr
    intro z
    have hc' := (continuousAt_id (x := target r)).mul_const
      |localMean F (sign ∘ b) z - table F (sign ∘ b) (k+1) 0 0|
    exact (hc'.eventually (gt_mem_nhds (hs z))).mono fun _ hh => le_of_lt hh
  have right : ∀ᶠ w in 𝓝[>] (target r), target r < w := self_mem_nhdsWithin
  obtain ⟨w,hw,hcap⟩ := (right.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have hv := (target_gt hr).trans hw
  refine ⟨(w-1)/(w+1),?_,(secure_iff _ _ _ _).mpr ((private_iff hv _ _ _).mpr ⟨ht,hcap⟩)⟩
  rw [optimum_eq hr, div_lt_div_iff₀ (by linarith [target_gt hr]) (by linarith)]
  linarith

end WeakPrivacy.Square
