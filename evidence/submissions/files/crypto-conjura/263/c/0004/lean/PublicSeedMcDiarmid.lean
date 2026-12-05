import Mathlib

namespace Lhl.PublicSeed

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

private def avg {α : Type*} [Fintype α] (g : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, g x

private theorem avg_le {α : Type*} [Fintype α] {g h : α → ℝ}
    (hle : ∀ x, g x ≤ h x) : avg g ≤ avg h :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hle x) (by positivity)

private theorem avg_constant {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α => c) = c := by
  simp [avg, nsmul_eq_mul]

private theorem avg_sub {α : Type*} [Fintype α] (g h : α → ℝ) :
    avg (fun x => g x - h x) = avg g - avg h := by
  rw [avg, avg, avg, Finset.sum_sub_distrib, mul_sub]

private theorem avg_mul_const {α : Type*} [Fintype α] (g : α → ℝ) (c : ℝ) :
    avg (fun x => g x * c) = avg g * c := by
  rw [avg, avg, ← Finset.sum_mul, mul_assoc]

private theorem avg_const_mul {α : Type*} [Fintype α] (g : α → ℝ) (c : ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp_rw [mul_comm c, avg_mul_const]

private theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (g : β → ℝ) : avg (fun x => g (e x)) = avg g := by
  rw [avg, avg, Fintype.card_congr e, Equiv.sum_comp e]

private theorem avg_prod {α β : Type*} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    avg g = avg (fun x => avg (fun y => g (x,y))) := by
  unfold avg
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, ← Finset.mul_sum,
    mul_assoc]

private theorem avg_exp {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (c t : ℝ) (hc : 0 ≤ c) (ht : 0 < t)
    (hrange : ∀ x y, |g x-g y| ≤ c) :
    avg (fun x => Real.exp (t*(g x-avg g))) ≤ Real.exp (t^2*c^2/8) := by
  classical
  letI : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let μ : Measure α := (PMF.uniformOfFintype α).toMeasure
  let _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have atom (x : α) : μ.real {x} = (Fintype.card α : ℝ)⁻¹ := by
    rw [Measure.real_def, show μ {x} = PMF.uniformOfFintype α x from
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [ENNReal.toReal_inv]
  have havg (f : α → ℝ) : ∫ x, f x ∂μ = avg f := by
    rw [integral_fintype Integrable.of_finite, avg, Finset.mul_sum]
    simp [atom, smul_eq_mul]
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have abs_width : |g hi-g lo|=g hi-g lo :=
    abs_of_nonneg (sub_nonneg.mpr (hlo hi (Finset.mem_univ _)))
  have hwidth : g hi-g lo ≤ c := by simpa only [abs_width] using hrange hi lo
  have mean0 : ∫ x, g x - avg g ∂μ = 0 := by
    rw [havg, avg_sub, avg_constant, sub_self]
  have meas : AEMeasurable (fun x => g x-avg g) μ := by
    apply Measurable.aemeasurable
    intro s _
    trivial
  have hb : ∀ᵐ x ∂μ, g x-avg g ∈ Set.Icc (g lo-avg g) (g hi-avg g) :=
    ae_of_all _ fun x => ⟨sub_le_sub_right (hlo _ (Finset.mem_univ _)) _,
       sub_le_sub_right (hhi _ (Finset.mem_univ _)) _⟩
  have hh := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero meas hb mean0 ht
  rw [mgf, havg] at hh
  apply hh.trans
  apply Real.exp_le_exp.mpr
  simp only [coe_nnnorm, Real.norm_eq_abs]
  rw [show g hi - avg g - (g lo - avg g) = g hi-g lo by ring, abs_width]
  nlinarith [mul_nonneg (sq_nonneg t) (mul_nonneg (sub_nonneg.mpr hwidth)
      (show 0 ≤ c+(g hi-g lo) by linarith [abs_nonneg (g hi-g lo)]))]

private theorem insert_diff {Ω : Type*} [Fintype Ω] [Nonempty Ω] (n : ℕ)
    (g : (Fin (n+1) → Ω) → ℝ) (c : Fin (n+1) → ℝ)
    (hbd : ∀ i v v', (∀ j, j ≠ i → v j = v' j) → |g v-g v'| ≤ c i) (x y : Ω) :
    |avg (fun t => g (Fin.cons x t)) - avg (fun t => g (Fin.cons y t))| ≤ c 0 := by
  rw [← avg_sub, abs_le]
  constructor
  · rw [← avg_constant (α := Fin n → Ω) (-c 0)]
    apply avg_le
    intro v
    exact (abs_le.mp (hbd 0 _ _ (by intro j hj; cases Fin.eq_zero_or_eq_succ j with
      | inl h => exact (hj h).elim
      | inr h => obtain ⟨j,rfl⟩ := h; simp))).1
  · rw [← avg_constant (α := Fin n → Ω) (c 0)]
    apply avg_le
    intro v
    exact (abs_le.mp (hbd 0 _ _ (by intro j hj; cases Fin.eq_zero_or_eq_succ j with
      | inl h => exact (hj h).elim
      | inr h => obtain ⟨j,rfl⟩ := h; simp))).2

private theorem mgf_fin {Ω : Type*} [Fintype Ω] [Nonempty Ω] (n : ℕ)
    (g : (Fin n → Ω) → ℝ) (c : Fin n → ℝ)
    (hbd : ∀ i v v', (∀ j, j ≠ i → v j = v' j) → |g v-g v'| ≤ c i)
    (t : ℝ) (ht : 0 < t) :
    avg (fun v => Real.exp (t*(g v - avg g))) ≤
      Real.exp (t^2*(∑ i, c i^2)/8) := by
  induction n with
  | zero =>
    let v : Fin 0 → Ω := Fin.elim0
    have h (w : Fin 0 → Ω) : w = v := Subsingleton.elim _ _
    have heq : g = fun _ => g v := funext fun w => congrArg g (h w)
    have av : avg g = g v := by rw [heq, avg_constant]
    have point : (fun w => Real.exp (t * (g w-avg g))) = fun _ => (1:ℝ) := by
      funext w
      rw [av, h w, sub_self, mul_zero, Real.exp_zero]
    rw [point, avg_constant, Fin.sum_univ_zero, mul_zero, zero_div, Real.exp_zero]
  | succ n ih =>
    let B (x : Ω) (v : Fin n → Ω) := g (Fin.cons x v)
    let m (x : Ω) := avg (B x)
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Ω)
    have mean : avg g = avg m := by
      rw [← avg_equiv e g, avg_prod]
      rfl
    have hc (i : Fin (n+1)) : 0 ≤ c i := by
      let v : Fin (n+1) → Ω := fun _ => Classical.choice inferInstance
      simpa using hbd i v v (fun _ _ => rfl)
    let tail := Real.exp (t^2*(∑ i : Fin n, c i.succ ^ 2)/8)
    have hb (x : Ω) : avg (fun v => Real.exp (t*(B x v - m x))) ≤ tail := by
      apply ih (B x) (fun i => c i.succ)
      intro i v v' hv
      apply hbd i.succ
      intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · simp
      · simp [hv k (by intro he; exact hj (congrArg Fin.succ he))]
    calc
      _ = avg (fun x => Real.exp (t*(m x-avg m)) *
          avg (fun v => Real.exp (t*(B x v-m x)))) := by
        rw [← avg_equiv e (fun v => Real.exp (t*(g v-avg g))), avg_prod]
        congr 1
        funext x
        rw [← avg_const_mul]
        congr 1
        funext v
        rw [← Real.exp_add, ← mean]
        apply congrArg Real.exp
        change t*(B x v-avg g) = t*(m x-avg g)+t*(B x v-m x)
        ring
      _ ≤ avg (fun x => Real.exp (t*(m x-avg m)) * tail) :=
        avg_le fun x => mul_le_mul_of_nonneg_left (hb x) (by positivity)
      _ = avg (fun x => Real.exp (t*(m x-avg m))) * tail := avg_mul_const _ _
      _ ≤ Real.exp (t^2*c 0^2/8) * tail :=
        mul_le_mul_of_nonneg_right (avg_exp m (c 0) t (hc _) ht (insert_diff n g c hbd)) (by positivity)
      _ = _ := by
        rw [← Real.exp_add, Fin.sum_univ_succ]
        congr 1
        ring

/-- McDiarmid's upper tail for the uniform law of a finite product. -/
theorem fact_mcd {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (g : (ι → Ω) → ℝ) (c : ι → ℝ)
    (hbd : ∀ i (v v' : ι → Ω), (∀ j, j ≠ i → v j = v' j) → |g v - g v'| ≤ c i)
    {lam : ℝ} (hlam : 0 < lam) :
    ((Finset.univ.filter
        (fun v : ι → Ω => (Fintype.card (ι → Ω) : ℝ)⁻¹ * ∑ v', g v' + lam ≤ g v)).card : ℝ)
      / Fintype.card (ι → Ω)
      ≤ Real.exp (-(2 * lam ^ 2) / ∑ i, c i ^ 2) := by
  classical
  change ((Finset.univ.filter (fun v => avg g + lam ≤ g v)).card : ℝ) /
      Fintype.card (ι → Ω) ≤ _
  let Q := ∑ i, c i^2
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  by_cases Qpos : 0 < Q
  · let t := 4*lam/Q
    have ht : 0 < t := by dsimp [t]; positivity
    let e := Fintype.equivFin ι
    let E : (Fin (Fintype.card ι) → Ω) ≃ (ι → Ω) :=
      ⟨fun v i => v (e i), fun v i => v (e.symm i),
        fun v => funext (by intro i; simp), fun v => funext (by intro i; simp)⟩
    have mean : avg (fun v => g (E v)) = avg g := avg_equiv E g
    have blocks : ∀ i v v', (∀ j, j ≠ i → v j = v' j) →
        |g (E v)-g (E v')| ≤ c (e.symm i) := by
      intro i v v' hv
      apply hbd (e.symm i)
      intro j hj
      apply hv
      intro same
      exact hj (by simpa using congrArg e.symm same)
    have bound := mgf_fin (Fintype.card ι) (fun v => g (E v)) (fun i => c (e.symm i))
      blocks t ht
    have moment : avg (fun v => Real.exp (t*(g v-avg g))) ≤ Real.exp (t^2*Q/8) := by
      rw [mean, avg_equiv E (fun v => Real.exp (t*(g v-avg g))),
        Equiv.sum_comp e.symm (fun i => c i ^ 2)] at bound
      exact bound
    let hit := fun v => avg g+lam ≤ g v
    have pointwise (v : ι → Ω) :
        (if hit v then (1:ℝ) else 0) ≤ Real.exp (t*(g v-avg g)) * (Real.exp (t*lam))⁻¹ := by
      split_ifs with h
      · apply (le_div_iff₀ (Real.exp_pos _)).mpr
        rw [one_mul]
        apply Real.exp_le_exp.mpr
        dsimp [hit] at h
        gcongr
        linarith
      · positivity
    calc
      _ = avg (fun v => if hit v then (1:ℝ) else 0) := by
        have hcard : ((Finset.univ.filter hit).card : ℝ) =
            ∑ v, if hit v then (1:ℝ) else 0 := by
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> norm_num)
        change ((Finset.univ.filter hit).card : ℝ) / Fintype.card (ι → Ω) = _
        rw [hcard, div_eq_inv_mul]
        rfl
      _ ≤ avg (fun v => Real.exp (t*(g v-avg g)) * (Real.exp (t*lam))⁻¹) :=
        avg_le pointwise
      _ ≤ Real.exp (t^2*Q/8) * (Real.exp (t*lam))⁻¹ := by
        rw [avg_mul_const]
        exact mul_le_mul_of_nonneg_right moment (by positivity)
      _ = _ := by
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1
        change t^2*Q/8 + -(t*lam) = -(2*lam^2)/Q
        dsimp [t]
        field_simp
        ring
  · have hQ : Q = 0 := le_antisymm (le_of_not_gt Qpos) Q0
    rw [show (∑ i, c i^2) = 0 from hQ, div_zero, Real.exp_zero]
    have hcard : (0:ℝ) < Fintype.card (ι → Ω) := by exact_mod_cast Fintype.card_pos
    apply (div_le_iff₀ hcard).mpr
    rw [one_mul, ← Finset.card_univ]
    exact_mod_cast Finset.card_filter_le _ _

#print axioms fact_mcd

end

end Lhl.PublicSeed
