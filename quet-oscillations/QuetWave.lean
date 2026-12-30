module

public import QuetEnergy

@[expose] public section

/-!
# The continuous block wave

The same parabola, rescaled to each actual block, glues continuously
at its zeros. Its mean is −1/6 on every whole block, whatever its length.
-/

namespace Quet
open Real Filter Topology Set intervalIntegral
noncomputable section

def Cell (x : ℝ) (p : ℕ) := 1 ≤ p ∧ (a p:ℝ) ≤ x ∧ x < a (p+1)

lemma cell_of_block {x : ℝ} (hx : 1 ≤ x) {p j : ℕ} (h : Block ⌊x⌋₊ p j) :
    Cell x p := by
  have hl : a p ≤ ⌊x⌋₊ := Nat.le.intro h.position
  have hu : ⌊x⌋₊+1 ≤ a (p+1) := by
    rw [step h.positive,← h.position]
    exact Nat.add_le_add_left h.offset _
  exact ⟨h.positive,(show (a p:ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hl).trans
    (Nat.floor_le (by linarith)),(Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hu)⟩

lemma cell_exists {x : ℝ} (hx : 1 ≤ x) : ∃ p : ℕ, Cell x p := by
  obtain ⟨p,j,h⟩ := block_cover (show 1 ≤ ⌊x⌋₊ from Nat.le_floor (by simpa))
  exact ⟨p,cell_of_block hx h⟩

lemma Cell.unique {x : ℝ} {p q : ℕ} (h : Cell x p) (h' : Cell x q) : p = q := by
  have he : a p < a (q+1) := by exact_mod_cast h.2.1.trans_lt h'.2.2
  have hf : a q < a (p+1) := by exact_mod_cast h'.2.1.trans_lt h.2.2
  have := increasing.lt_iff_lt.mp he
  have := increasing.lt_iff_lt.mp hf
  omega

def cellIndex (x : ℝ) := if hx : 1 ≤ x then (cell_exists hx).choose else 1

def arc (p : ℕ) (x : ℝ) := phase ((x-a p)/inc p)
def wave (x : ℝ) := arc (cellIndex x) x

lemma inc_half {p : ℕ} (hp : 1 ≤ p) : (p:ℝ) < 2*inc p := by
  have h := (middle_block hp).offset
  exact_mod_cast (show p < 2*inc p by omega)

lemma inc_pos {p : ℕ} (hp : 1 ≤ p) : (0:ℝ) < inc p :=
  by linarith [inc_half hp,Nat.cast_nonneg (α := ℝ) p]

lemma step_cast {p : ℕ} (hp : 1 ≤ p) :
    (a (p+1):ℝ) = a p + (inc p:ℝ) := by rw [step hp,Nat.cast_add]

lemma wave_cell {x : ℝ} {p : ℕ} (h : Cell x p) : wave x = arc p x := by
  have hh : 1 ≤ a p := h.1.trans (increasing.id_le p)
  have hx : 1 ≤ x := le_trans (by exact_mod_cast hh) h.2.1
  rw [wave,cellIndex,dite_eq_left hx,(cell_exists hx).choose_spec.unique h]

lemma wave_node {p : ℕ} (hp : 1 ≤ p) : wave (a p) = 0 := by
  rw [wave_cell (show Cell (a p) p from
    ⟨hp,le_rfl,by exact_mod_cast increasing (Nat.lt_succ_self p)⟩)]
  simp [arc,phase]

lemma wave_closed {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : x ∈ Icc (a p:ℝ) (a (p+1))) :
    wave x = arc p x := by
  rcases hx.2.eq_or_lt with h|h
  · rw [h,wave_node (by omega),arc,step_cast hp,add_sub_cancel_left,
      div_self (inc_pos hp).ne']
    norm_num [phase]
  exact wave_cell ⟨hp,hx.1,h⟩

lemma wave_continuous : Continuous wave := by
  have h (k : ℕ) : ContinuousOn wave (Iic (a (k+1):ℝ)) := by
    induction k with
    | zero =>
      norm_num
      apply ContinuousOn.congr (f := arc 1) (by unfold arc phase; fun_prop)
      intro x hx
      rcases (show x ≤ 1 from hx).eq_or_lt with he|he
      · subst x
        have hu := wave_node (le_refl 1)
        simpa [phase,arc] using hu
      rw [wave,cellIndex,dite_eq_right (not_le_of_gt he)]
    | succ k ih =>
      have hg : ContinuousOn wave (Icc (a (k+1):ℝ) (a (k+1+1))) := by
        apply ContinuousOn.congr (f := arc (k+1)) (by unfold arc phase; fun_prop)
        exact fun _ hx => wave_closed (by omega) hx
      rw [← Iic_union_Icc_eq_Iic (show (a (k+1):ℝ) ≤ a (k+1+1) by
        exact_mod_cast increasing.monotone (Nat.le_succ _))]
      exact ih.union_of_isClosed hg isClosed_Iic isClosed_Icc
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨k,hk⟩ := exists_nat_gt x
  have ht : k ≤ a (k+1) := (Nat.le_succ k).trans (increasing.id_le _)
  exact (h k).continuousAt (Iic_mem_nhds (hk.trans_le (by exact_mod_cast ht)))

lemma Cell.fraction {x : ℝ} {p : ℕ} (h : Cell x p) :
    0 ≤ (x-a p)/inc p ∧ (x-a p)/inc p ≤ 1 := by
  have hh := h.2.2
  rw [step_cast h.1] at hh
  exact ⟨div_nonneg (sub_nonneg.mpr h.2.1) (inc_pos h.1).le,
    (div_le_iff₀ (inc_pos h.1)).mpr (by linarith)⟩

lemma wave_range {x : ℝ} (hx : 1 ≤ x) : -(1/4) ≤ wave x ∧ wave x ≤ 0 := by
  obtain ⟨p,h⟩ := cell_exists hx
  rw [wave_cell h,arc,phase]
  obtain ⟨hl,hu⟩ := h.fraction
  constructor <;> nlinarith [sq_nonneg ((x-a p)/inc p-1/2)]

lemma wave_at_floor {x : ℝ} (hx : 1 ≤ x) {p j : ℕ} (h : Block ⌊x⌋₊ p j) :
    |wave x - phase ((j:ℝ)/p)| * fourth p ≤ 4 := by
  have hp : 0 < (p:ℝ) := by linarith [h.one_le]
  have hu := cell_of_block hx h
  let y := (x-a p)/inc p
  let z := (j:ℝ)/p
  have hy : 0 ≤ y ∧ y ≤ 1 := hu.fraction
  have hz : 0 ≤ z ∧ z ≤ 1 := ⟨by unfold z; positivity, (div_le_iff₀ hp).mpr
    (by linarith only [h.offset_le])⟩
  have hh : |wave x - phase z| ≤ |y-z| := by
    rw [wave_cell hu,arc]
    change |phase y - phase z| ≤ _
    rw [show phase y - phase z = (y-z)*(y+z-1) by unfold phase; ring,abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith only [hy,hz]
  have hfl : (a p:ℝ)+j = ⌊x⌋₊ := by exact_mod_cast h.position
  have hy' : y * inc p = x-a p := div_mul_cancel₀ _ (inc_pos h.positive).ne'
  have hz' : z * (p:ℝ) = j := div_mul_cancel₀ _ hp.ne'
  have hi : (inc p:ℝ) ≤ p := by exact_mod_cast inc_le_self h.positive
  have hl : (p:ℝ)-inc p ≤ 3*√p := by
    nlinarith [Real.sqrt_nonneg (p:ℝ),Real.sq_sqrt hp.le,lag_sq h.positive]
  have he : |y-z| * p ≤ 4*√p := by
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_le]
    have h1 := mul_le_mul_of_nonneg_right hy.2 (sub_nonneg.mpr hi)
    have h2 := mul_nonneg hy.1 (sub_nonneg.mpr hi)
    constructor <;> linarith only [hfl,hy',hz',hl,h1,h2,Nat.floor_le
      (show 0 ≤ x by linarith),Nat.lt_floor_add_one x,Real.one_le_sqrt.mpr h.one_le]
  have ht : fourth p ≤ √p := by nlinarith [fourth_sq p,fourth_ge h.one_le]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = |wave x - phase z| * p * fourth p := by unfold z; ring
    _ ≤ 4*√p * √p := mul_le_mul ((mul_le_mul_of_nonneg_right hh hp.le).trans he)
      ht (fourth_pos _) (by positivity)
    _ = _ := by rw [mul_assoc,← sq,Real.sq_sqrt hp.le]

def centered (x : ℝ) := wave x + 1/6

lemma centered_continuous : Continuous centered := wave_continuous.add continuous_const

lemma centered_bound {x : ℝ} (hx : 1 ≤ x) : |centered x| ≤ 1 := by
  rw [centered,abs_le]
  constructor <;> linarith only [wave_range hx]

lemma integral_cell {p : ℕ} (hp : 1 ≤ p) :
    ∫ t in (a p:ℝ)..(a (p+1):ℝ), centered t = 0 := by
  let y := fun t : ℝ => (t-a p)/inc p
  let Y := fun t : ℝ => inc p * (y t ^ 3 / 3 - y t ^ 2 / 2 + y t / 6)
  have ht := inc_pos hp
  have hu : (a p:ℝ) ≤ a (p+1) := by exact_mod_cast increasing.monotone (Nat.le_succ p)
  have hd : ∀ t ∈ uIcc (a p:ℝ) (a (p+1):ℝ), HasDerivAt Y (centered t) t := by
    rw [uIcc_of_le hu]
    intro t h
    have hy : HasDerivAt y (1/(inc p:ℝ)) t :=
      ((hasDerivAt_id' t).sub_const _).div_const _
    have hz := (((((hy.pow 3).div_const 3).sub ((hy.pow 2).div_const 2)).add
      (hy.div_const 6)).const_mul (inc p:ℝ))
    rw [centered,wave_closed hp h,arc,phase]
    convert hz using 1
    unfold y
    push_cast
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (centered_continuous.intervalIntegrable _ _)]
  unfold Y y
  rw [step_cast hp,add_sub_cancel_left,div_self ht.ne']
  ring

lemma integral_nodes {p : ℕ} (hp : 1 ≤ p) :
    ∫ t in (1:ℝ)..(a p:ℝ), centered t = 0 := by
  induction p,hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    rw [← integral_add_adjacent_intervals (centered_continuous.intervalIntegrable _ (a p:ℝ))
      (centered_continuous.intervalIntegrable _ _),ih,integral_cell hp,add_zero]

lemma centered_primitive {x : ℝ} (hx : 1 ≤ x) :
    |∫ t in (1:ℝ)..x, centered t| ≤ 3*√x := by
  obtain ⟨p,j,h⟩ := block_cover (Nat.le_floor (by simpa using hx) : 1 ≤ ⌊x⌋₊)
  have hu := cell_of_block hx h
  have h1 : (1:ℝ) ≤ a p := by exact_mod_cast h.positive.trans (increasing.id_le p)
  rw [← integral_add_adjacent_intervals (centered_continuous.intervalIntegrable _ (a p:ℝ))
    (centered_continuous.intervalIntegrable _ _),integral_nodes h.positive,zero_add]
  have h2 := norm_integral_le_of_norm_le_const (a := (a p:ℝ)) (b := x) (f := centered)
    (C := 1) (fun t ht => by
      rw [Real.norm_eq_abs]
      exact centered_bound (h1.trans (by rw [uIoc_of_le hu.2.1] at ht; exact ht.1.le)))
  rw [Real.norm_eq_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr hu.2.1)] at h2
  have he := hu.2.2
  rw [step_cast hu.1] at he
  have hr := (h.root_index).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (Nat.floor_le (show 0 ≤ x by linarith))) (by norm_num))
  have hi : (inc p:ℝ) ≤ p := by exact_mod_cast inc_le_self h.positive
  linarith only [h2,hi,hr,he]

end
end Quet
