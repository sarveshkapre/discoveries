import Ranked.Sort

/-!
# The interval of cuts for one rank

For a fixed vector of remaining proportions w, the new piece u
ranks above wⱼ(1-u) precisely when u exceeds wⱼ/(1+wⱼ).
All intervals use the same endpoint convention.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

def band (i : ℕ) : Set Mark :=
  {p | p.1 ∈ Ico (contract (p.2 i)) (upper i p.2)}

theorem contract_meas : Measurable contract := by unfold contract; fun_prop

theorem upper_meas (i : ℕ) : Measurable (upper i) := by
  cases i with
  | zero => exact measurable_const
  | succ i => exact contract_meas.comp (measurable_pi_apply _)

theorem band_meas (i : ℕ) : MeasurableSet (band i) :=
  (measurableSet_le (contract_meas.comp ((measurable_pi_apply i).comp measurable_snd))
    measurable_fst).inter (measurableSet_lt measurable_fst ((upper_meas i).comp measurable_snd))

theorem limits {w : Row} (h : Valid w) (a : Antitone w) (i : ℕ) :
    0 < contract (w i) ∧ contract (w i) ≤ upper i w ∧ upper i w ≤ 1 := by
  refine ⟨div_pos (h.1 _) (add_pos zero_lt_one (h.1 _)),?_⟩
  cases i with
  | zero => exact ⟨(contract_mem (h.mem _).1).2.le,le_rfl⟩
  | succ i => exact ⟨contract_mono (h.mem _).1 (h.mem _).1 (a (Nat.le_succ _)),
      (contract_mem (h.mem _).1).2.le⟩

theorem over_iff {a u : ℝ} (ha : 0 < a) :
    u < (1-u)*a ↔ u < contract a := by
  rw [contract, lt_div_iff₀ (add_pos zero_lt_one ha)]
  constructor <;> intro h <;> linarith

theorem band_iff {w : Row} (h : Valid w) (a : Antitone w)
    {u : ℝ} (hu : u < 1) (i : ℕ) :
    (u,w) ∈ band i ↔ ∀ j : ℕ, (u < (1-u)*w j ↔ j < i) := by
  have m : Antitone (contract ∘ w) :=
    fun j k e => contract_mono (h.mem _).1 (h.mem _).1 (a e)
  simp_rw [fun j => over_iff (u := u) (a := w j) (h.1 j)]
  constructor
  · rintro ⟨l,b⟩ j
    constructor
    · exact fun e => lt_of_not_ge fun ij => e.not_ge ((m ij).trans l)
    · intro ji
      cases i with
      | zero => omega
      | succ i => exact lt_of_lt_of_le b (m (Nat.le_of_lt_succ ji))
  · intro e
    refine ⟨le_of_not_gt fun t => lt_irrefl i ((e i).mp t),?_⟩
    cases i with
    | zero => exact hu
    | succ i => exact (e i).mpr (Nat.lt_succ_self i)

theorem Regular.slot_band {w : Row} (r : Regular w) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (i : ℕ) : (u,scaled (1-u) w) ∈ slot i ↔ (u,sorted w) ∈ band i := by
  have mono : Antitone (scaled (1-u) (sorted w)) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (r.sorted_anti.antitone h) (complement_mem hu).1
  let A := above (scaled (1-u) w) u
  let B := above (scaled (1-u) (sorted w)) u
  have fin : A.Finite :=
    (r.toValid.finite hu.1).subset fun j h =>
      lt_of_lt_of_le h (mul_le_of_le_one_left (r.toValid.mem j).1 (complement_mem hu).2)
  have eq : B = r.orderEquiv ⁻¹' A := by unfold B; rw [r.perm]; rfl
  have n : B.ncard = A.ncard := by
    rw [← ncard_image_of_injective B r.orderEquiv.injective, eq,
      image_preimage_eq _ r.orderEquiv.surjective]
  have fb : B.Finite := eq.symm ▸ fin.preimage r.orderEquiv.injective.injOn
  have count (k : ℕ) : (↑(Finset.range k) : Set ℕ).ncard = k := by
    rw [ncard_coe_finset, Finset.card_range]
  rw [slot_iff fin, band_iff r.sorted_valid r.sorted_anti.antitone hu.2]
  constructor
  · intro e
    have c := n.trans e
    intro j
    change j ∈ B ↔ j < i
    constructor
    · intro hj
      have sub : (↑(Finset.range (j+1)) : Set ℕ) ⊆ B :=
        fun k hk => lt_of_lt_of_le hj (mono (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
      have le := ncard_le_ncard sub fb
      rw [count, c] at le
      exact le
    · intro ji
      by_contra ne
      have sub : B ⊆ ↑(Finset.range j) := fun k hk =>
        Finset.mem_range.mpr (lt_of_not_ge fun jk => ne (lt_of_lt_of_le hk (mono jk)))
      have le := ncard_le_ncard sub (Finset.finite_toSet _)
      rw [count, c] at le
      exact ji.not_ge le
  · intro e
    have s : B = ↑(Finset.range i) := Set.ext fun j => (e j).trans Finset.mem_range.symm
    exact n.symm.trans (s ▸ count i)

end Ranked
