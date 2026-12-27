import Ranked.Laws
import Ranked.Paintbox
import Ranked.Beta

/-!
# Add one block in a prescribed partition

Its label j is the marked atom. All the other labels are counted in
the order left after removing j. This gives an exact bijection and
avoids any overcounting when block sizes coincide.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
namespace Ranked
variable {α : Type}

def addLabel (a : α ↪ ℕ) (j : ℕ) : Option α ↪ ℕ where
  toFun := fun x => Option.elim x j (fun i => omitAt j (a i))
  inj' := by
    rintro (_|x) (_|y) e
    · rfl
    · exact (omitAt_ne j (a y) e.symm).elim
    · exact (omitAt_ne j (a x) e).elim
    · exact congrArg some (a.injective (omitAt_inj j e))

theorem label_bijective :
    Function.Bijective (fun p : (α ↪ ℕ) × ℕ => addLabel p.1 p.2) := by
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ e
    have q : i = j := DFunLike.congr_fun e none
    subst j
    have h : a = b := by
      ext x
      exact omitAt_inj i (DFunLike.congr_fun e (some x))
    exact Prod.ext h rfl
  · intro b
    have h (x : α) : b (some x) ≠ b none := b.injective.ne (by simp)
    choose a ha using fun x => omitAt_surj (h x)
    have inj : Function.Injective a := by
      intro x y e
      have g := b.injective ((ha x).symm.trans ((congrArg _ e).trans (ha y)))
      exact Option.some.inj g
    refine ⟨(⟨a,inj⟩,b none),?_⟩
    ext x
    cases x with
    | none => rfl
    | some x => exact ha x

def addEquiv (α : Type) : ((α ↪ ℕ) × ℕ) ≃ (Option α ↪ ℕ) :=
  Equiv.ofBijective _ label_bijective

variable [Fintype α]

theorem paint_bound (b : α → ℕ) (a : α ↪ ℕ) {w : Row} (h : ∀ i, w i ∈ Icc (0:ℝ) 1) :
    paint b a w ∈ Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun _ _ => pow_nonneg (h _).1 _,
    prod_le_one (fun _ _ => pow_nonneg (h _).1 _) fun _ _ =>
      pow_le_one₀ (h _).1 (h _).2⟩

theorem paint_scale (b : α → ℕ) (a : α ↪ ℕ) (w : Row) (t : ℝ) :
    paint b a (scaled t w) = t^(∑ i, b i)*paint b a w := by
  simp only [paint, scaled, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]

def probePower (k : ℕ) (b : α → ℕ) (a : α ↪ ℕ) : Mark → ℝ :=
  fun p => max 0 (min 1 (p.1^k*paint b a p.2))

theorem power_probe (k : ℕ) (b : α → ℕ) (a : α ↪ ℕ) : Probe (probePower k b a) 1 := by
  constructor
  · exact measurable_const.max (measurable_const.min
      ((measurable_fst.pow_const k).mul ((paint_meas b a).comp measurable_snd)))
  · intro p
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem power_value (k : ℕ) (b : α → ℕ) (a : α ↪ ℕ) (p : Mark)
    (h : p.1 ∈ Icc (0:ℝ) 1) (s : ∀ i, p.2 i ∈ Icc (0:ℝ) 1) :
    probePower k b a p = p.1^k*paint b a p.2 := by
  have e := weight_mem (c := p.1^k) ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩ (paint_bound b a s)
  rw [probePower, min_eq_right e.2, max_eq_right e.1]

theorem term_paint (b : Option α → ℕ) (a : α ↪ ℕ) (j : ℕ) (hb : 0 < b none) :
    term (probePower (b none-1) (b ∘ some) a) j = paint_mean gem b (addLabel a j) := by
  apply integral_congr_ae
  filter_upwards [gem_valid] with w h
  rw [power_value _ _ _ _ (h.mem j) (fun k => h.mem (omitAt j k))]
  change w j * (w j^(b none-1)*_) = _
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hb, paint, paint, Fintype.prod_option]
  rfl

theorem first_paint (k : ℕ) (b : α → ℕ) (a : α ↪ ℕ) :
    first (probePower k b a) = beta k (∑ i, b i) * paint_mean gem b a := by
  let f := probePower k b a
  have e := power_probe k b a
  rw [first, peel_bounded (f := fun w => f (mark 0 w)) (e.meas.comp (mark_meas 0))
    (fun _ => e.bounds _), beta, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [unit_support] with u hu
  rw [paint_mean, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [gem_valid] with w h
  rw [first_mark]
  unfold f
  rw [power_value k b a (u,scaled (1-u) w) ⟨hu.1.le,hu.2.le⟩
    (fun i => weight_mem (complement_mem hu) (h.mem i))]
  dsimp only
  rw [paint_scale, mul_assoc]

theorem add_sum (b : Option α → ℕ) (a : α ↪ ℕ) (h : 0 < b none) :
    (∑' j, ENNReal.ofReal (paint_mean gem b (addLabel a j))) =
    ENNReal.ofReal (beta (b none-1) (∑ i, b (some i))) *
      ENNReal.ofReal (paint_mean gem (b ∘ some) a) := by
  have e := power_probe (b none-1) (b ∘ some) a
  simp_rw [← fun j => term_paint b a j h]
  rw [← ENNReal.ofReal_tsum_of_nonneg e.term_nonneg e.series.summable, e.series.tsum_eq,
    first_paint, ENNReal.ofReal_mul (by rw [beta_eq]; positivity)]
  rfl

end Ranked
