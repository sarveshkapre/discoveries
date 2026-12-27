import Ranked.NoTies

/-!
# Turn decreasing order into a permutation

Every positive size has finitely many larger sizes. If piece j has
k larger pieces, their different ranks fill the k places before j.
This rules out missing ranks without any finite truncation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace Ranked

def above (w : Row) (t : ℝ) := {j | t < w j}

def position (w : Row) (j : ℕ) := (above w (w j)).ncard

theorem Valid.finite {w : Row} (h : Valid w) {t : ℝ} (ht : 0 < t) :
    (above w t).Finite := by
  have a : ∀ᶠ j in cofinite, w j < t := h.2.summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds ht)
  change {j | w j < t}ᶜ.Finite at a
  exact a.subset fun j hj => not_lt.mpr (show t ≤ w j from le_of_lt hj)

structure Regular (w : Row) : Prop where
  toValid : Valid w
  distinct : Function.Injective w

theorem gem_regular : ∀ᵐ w ∂gem, Regular w := by
  filter_upwards [gem_valid, gem_distinct] with _ h e
  exact ⟨h,e⟩

namespace Regular
variable {w : Row} (r : Regular w)
include r

theorem earlier {i j : ℕ} (h : w i < w j) : position w j < position w i :=
  ncard_lt_ncard ⟨fun _ h' => lt_trans h h',fun sub => lt_irrefl (w j) (sub h)⟩
    (r.toValid.finite (r.toValid.1 _))

theorem pos_inj : Function.Injective (position w) := by
  intro i j e
  apply r.distinct
  exact le_antisymm (le_of_not_gt fun t => (r.earlier t).ne e)
    (le_of_not_gt fun t => (r.earlier t).ne e.symm)

theorem before (i : ℕ) :
    position w '' above w (w i) = Iio (position w i) := by
  apply eq_of_subset_of_ncard_le
  · rintro _ ⟨j,hj,rfl⟩
    exact r.earlier hj
  · rw [ncard_image_of_injective _ r.pos_inj, ncard_eq_toFinset_card']
    have q : (Iio (position w i)).toFinset = Finset.Iio (position w i) := by
      ext
      simp
    rw [q, Nat.card_Iio]
    exact le_rfl
  · exact finite_Iio _

theorem all_positions : Function.Bijective (position w) := by
  refine ⟨r.pos_inj,fun k => ?_⟩
  obtain ⟨m,⟨i,rfl⟩,hm⟩ :=
    (infinite_range_of_injective r.pos_inj).exists_notMem_finite (finite_Iic k)
  have a : k ∈ Iio (position w i) := show k < position w i from lt_of_not_ge hm
  rw [← r.before] at a
  exact image_subset_range _ _ a

def orderEquiv : Equiv.Perm ℕ := (Equiv.ofBijective (position w) r.all_positions).symm

@[simp] theorem pos_order (i : ℕ) : position w (r.orderEquiv i) = i :=
  r.orderEquiv.symm_apply_apply _

theorem order_anti : StrictAnti (w ∘ r.orderEquiv) := by
  intro i j h
  rcases lt_trichotomy (w (r.orderEquiv j)) (w (r.orderEquiv i)) with p|p|p
  · exact p
  · exact (h.ne' (r.orderEquiv.injective (r.distinct p))).elim
  · have e := r.earlier p
    simp only [pos_order] at e
    exact (h.not_ge e.le).elim

end Regular
end Ranked
