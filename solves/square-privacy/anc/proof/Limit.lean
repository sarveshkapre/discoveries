import Mix

/-! Pass from privacy of actual ordered rows to a limiting profile.
The finite choice argument permits the rule and map to vary with population size. -/

noncomputable section
namespace WeakPrivacy.Square
open Finset Filter Topology
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] {F : G → G}

lemma eventually_visible (h : Planar F) (hq : 1 < (Fintype.card G : ℝ))
    (f : G → ℝ) (u : G) :
    ∀ᶠ k : ℕ in atTop, ∃ z : Fin k → G, localMean F f z = blur F f u := by
  let δ := fun x : G => if x = u then (1:ℝ) else 0
  have hd : 0 < av δ := by
    simp [av, δ]
    positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((table_limit h hq δ 0 0).eventually (lt_mem_nhds hd))
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  cases k with
  | zero => omega
  | succ n =>
    have hm : ∃ x : Fin n → G, moment F 0 x = u := by
      by_contra! ha
      have ht : 0 < table F δ n 0 0 := hN n (by omega)
      simp [table, δ, ha] at ht
    obtain ⟨x,hx⟩ := hm
    refine ⟨Fin.cons (0 - ∑ i, x i) x, ?_⟩
    rw [local_eq]
    have hs : ∑ i, Fin.cons (0 - ∑ i, x i) x i = (0:G) := by
      simp [Fin.sum_univ_succ]
    have hu : ∑ i, F ((Fin.cons (0 - ∑ i, x i) x : Fin (n+1) → G) i) = u := by
      rw [← hx, moment, Fin.sum_univ_succ]
      simp [add_comm]
    rw [hs, neg_zero, hu]
    simpa [h.zero] using table_one h f 0 u

theorem limit_cap (h : Planar F) (hq : 1 < (Fintype.card G : ℝ)) {f : G → ℝ}
    {w : ℝ} (hw : 1 < w)
    (hp : ∃ᶠ k in atTop, PrivateAt F f k ((w-1)/(w+1))) (u : G) :
    Cap w (blur F f u) (av f) := by
  have ht : Tendsto (fun k => table F f (k+1) 0 0) atTop (𝓝 (av f)) :=
    (table_limit h hq f 0 0).comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto_of_tendsto_of_frequently
    ((ht.const_sub (blur F f u)).abs.const_mul w)
    ((ht.mul_const (blur F f u)).const_sub 1) ?_
  refine (hp.and_eventually (eventually_visible h hq f u)).mono ?_
  rintro k ⟨hk,z,hz⟩
  have hv := ((private_iff hw F f k).mp hk).2 z
  rw [hz] at hv
  exact hv

/-- Real sign attached to a Boolean class. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Target reciprocal error. -/
def target (r : ℝ) := r - 1 + 1/r

omit [AddCommGroup G] in
private lemma av_lt {g : G → ℝ} (hg : ∀ i, g i ≤ 1) (h : ∃ x, g x < 1) :
    av g < 1 := by
  obtain ⟨x,hx⟩ := h
  have hp : (0:ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  rw [av, div_lt_iff₀ hp]
  have he := sum_lt_sum (s := univ) (g := fun _ => (1:ℝ))
    (fun i _ => hg i) ⟨x,mem_univ _,hx⟩
  simpa using he

/-- Bias rigidity for rules that meet the target infinitely often. -/
theorem rigidity {r : ℤ} (hr : 3 ≤ r) (ho : Odd r) (hc : (Fintype.card G : ℤ) = r^2)
    (h : Planar F) {g : G → ℤ} (hg : ∀ i, g i = 1 ∨ g i = -1)
    {w : ℝ} (hw : target r ≤ w) (hm : 0 ≤ av (fun i => (g i : ℝ)))
    (hp : ∃ᶠ k in atTop, PrivateAt F (fun i => (g i : ℝ)) k ((w-1)/(w+1))) :
    w = target r ∧ av (fun i => (g i : ℝ)) = 1/(r : ℝ) := by
  let f := fun i => (g i : ℝ)
  have hr₃ : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hq : 1 < (Fintype.card G : ℝ) := by
    rw [show (Fintype.card G : ℝ) = (r : ℝ)^2 by exact_mod_cast hc]
    nlinarith
  have hw₁ : 1 < w := by
    unfold target at hw
    linarith [show (0:ℝ) < 1 / (r : ℝ) by positivity]
  have hle (i : G) : f i ≤ 1 := by
    unfold f
    rcases hg i with h|h <;> rw [h] <;> norm_num
  have hlt : av f < 1 := by
    apply av_lt hle
    by_contra! hn
    have hh : f = fun _ => 1 := funext fun i => le_antisymm (hle i) (hn i)
    obtain ⟨k,hk⟩ := hp.exists
    have ht : |table F f (k+1) 0 0| < 1 := hk.1
    simp [hh, table] at ht
  have hd (a : G) (ha : a ≠ 0) :
      Function.Bijective (fun t => (F (t+a)+F (t+a)) - (F t+F t)) := by
    convert h.double.comp (h.diff a ha) using 1
    ext t
    simp only [Function.comp_apply]
    abel
  refine optimal_profile (fun t => F t+F t) hd g hg hr ho hc hm hlt (sum_av _) ?_ hw
  intro u
  have hs := limit_cap h hq hw₁ hp u
  change w * |blur F f u - av f| ≤ 1 - av f * blur F f u at hs
  have he : ∑ t, (g (u + (F t + F t)) : ℝ) =
      (Fintype.card G : ℝ) * blur F f u := sum_av _
  dsimp only
  rw [he, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < Fintype.card G by linarith)]
  change w * (_ * |blur F f u - av f|) ≤ _ - av f * _
  linarith only [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ Fintype.card G by linarith)]

lemma flip_private (F : G → G) (f : G → ℝ) {w : ℝ} (hw : 1 < w) {k : ℕ}
    (hp : PrivateAt F f k ((w-1)/(w+1))) :
    PrivateAt F (fun i => -f i) k ((w-1)/(w+1)) := by
  rw [private_iff hw] at hp ⊢
  simp only [localMean, table, av, sum_neg_distrib, neg_div, abs_neg, Cap,
    neg_mul_neg, neg_sub_neg, abs_sub_comm] at hp ⊢
  exact hp

/-- Even a fresh choice of map and rule at each size cannot improve the target.
The statement is parameterized by the share group, of fixed square cardinality. -/
theorem converse {r : ℤ} (hr : 3 ≤ r) (ho : Odd r) (hc : (Fintype.card G : ℤ) = r^2)
    {w : ℝ} (hw : target r ≤ w)
    (hp : ∀ k, ∃ (F : G → G) (b : G → Bool), Planar F ∧
      PrivateAt F (sign ∘ b) k ((w-1)/(w+1))) : w = target r := by
  have hf : ∃ (F : G → G) (b : G → Bool), ∃ᶠ k in atTop,
      Planar F ∧ PrivateAt F (sign ∘ b) k ((w-1)/(w+1)) := by
    by_contra! hn
    obtain ⟨k,hk⟩ := (eventually_all.mpr fun F => eventually_all.mpr (hn F)).exists
    obtain ⟨F,b,hb⟩ := hp k
    exact hk F b hb.1 hb.2
  obtain ⟨F,b,hb⟩ := hf
  have h := hb.exists.choose_spec.1
  have hh := hb.mono fun _ hk => hk.2
  let g : G → ℤ := fun i => if b i then 1 else -1
  have hg (i : G) : g i = 1 ∨ g i = -1 := by simp [g]
  have he : sign ∘ b = fun i => (g i : ℝ) := by ext; simp [sign, g]
  rw [he] at hh
  by_cases hm : 0 ≤ av fun i => (g i : ℝ)
  · exact (rigidity hr ho hc h hg hw hm hh).1
  · have hw₁ : 1 < w := by
      have hr₃ : (3:ℝ) ≤ r := by exact_mod_cast hr
      unfold target at hw
      linarith [show (0:ℝ) < 1 / (r : ℝ) by positivity]
    refine (rigidity hr ho hc h (g := fun i => -g i) ?_ hw ?_ ?_).1
    · intro i
      rcases hg i with e|e <;> simp [e]
    · simp only [av, Int.cast_neg, sum_neg_distrib, neg_div] at *
      linarith
    · simp only [Int.cast_neg]
      exact hh.mono fun _ hk => flip_private _ _ hw₁ hk

end WeakPrivacy.Square
