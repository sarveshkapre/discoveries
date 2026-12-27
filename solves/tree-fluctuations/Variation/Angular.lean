import Variation.Strip

/-!
# Contraction on a finite grid

On the strip the number of grid points is small. Away from the strip
a high power of the affinity is small. Near zero we use a lower
power, retaining an integrable weight. The estimates are uniform
in the two sizes, even when their ratio is arbitrarily large.
-/

noncomputable section
namespace Variation.Gap
open Finset Real

def Damped (q : ℕ) := (1-narrow^2/8)^q ≤ (1/256:ℝ)

theorem damping : ∃ q, Damped q := by
  obtain ⟨q,h⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/256)
    (show 1-narrow^2/8 < 1 by have := narrow_pos; nlinarith)
  exact ⟨q,h.le⟩

def angular (q m : ℕ) (x : ℝ) (j : ℕ) :=
  share (1/4) j m * (affinity x (j/m))^q

def onStrip (m : ℕ) (x : ℝ) (j : ℕ) :=
  if j ∈ strip m x narrow then (j:ℝ)/(cutoff*m) else 0

variable {m n j q : ℕ} {x : ℝ}

private theorem angular_one (hx : 0 < x) (ux : x ≤ 1) (hj : 0 < j) (hm : j < m)
    (hq : Damped q) :
    angular q m x j ≤ (1/512)*share (1/8) j m +
      (1/256)*share (1/4) j m + onStrip m x j := by
  have pm := hj.trans hm
  have u : (j:ℝ)/m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hm.le)
  have v : 0 < (j:ℝ)/m := by positivity
  have a := affinity_nonneg hx.le v.le
  have b : angular q m x j ≤ share (1/4) j m :=
    mul_le_of_le_one_right (share_nonneg _ _ _) (pow_le_one₀ a (affinity_le hx v))
  have s := share_nonneg (1/8) j m
  have t := share_nonneg (1/4) j m
  have c := cutoff_pos
  have on : 0 ≤ onStrip m x j := by unfold onStrip; split <;> positivity
  rcases le_total ((j:ℝ)/m) cutoff with h | h
  · linarith [small_size pm h]
  rcases le_or_gt |x - (j:ℝ)/m| narrow with h' | h'
  · have p : 1 ≤ onStrip m x j := by
      rw [onStrip,if_pos (show j ∈ strip m x narrow from
        mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hm⟩,h'⟩),one_le_div (by positivity)]
      exact (le_div_iff₀ (by positivity)).mp h
    linarith [share_le (by norm_num : (0:ℝ) ≤ 1/4) hm.le pm]
  have y := pow_le_pow_left₀ a (affinity_gap hx v ux u h' narrow_pos) q
  unfold angular
  linarith only [s,on,mul_le_mul_of_nonneg_left (y.trans hq) t]

private theorem strip_sum (hm : 0 < m) (h : 1 ≤ narrow*m) (x : ℝ) :
    mass m (onStrip m x) ≤ 1/64 := by
  have pos := cutoff_pos
  have e : mass m (onStrip m x) =
      ∑ j ∈ strip m x narrow, 1/(cutoff*m) := by
    have a : (Ico 1 m).filter (fun j => j ∈ strip m x narrow) = strip m x narrow := by
      ext j
      simp only [strip,mem_filter]
      tauto
    rw [← a, sum_filter]
    unfold mass
    refine sum_congr rfl fun j hj => ?_
    have p : 0 < j := (mem_Ico.mp hj).1
    unfold onStrip
    split
    · field_simp
    simp
  rw [e,sum_const,nsmul_eq_mul, ← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have g := strip_card (x := x) hm h
  rw [narrow] at g ⊢
  linarith only [g]

theorem inner_bound (hm : 0 < m) (h : 1 ≤ narrow*m) (hq : Damped q)
    (hx : 0 < x) (ux : x ≤ 1) : mass m (angular q m x) ≤ 1/16 := by
  refine (mass_mono (fun _ hj lt => angular_one hx ux hj lt hq)).trans ?_
  rw [mass_add,mass_add,mass_mul,mass_mul]
  linarith only [strip_sum hm h x, share_mass (by norm_num : (0:ℝ) < 1/8) hm,
    share_mass (by norm_num : (0:ℝ) < 1/4) hm]

theorem grid_bound (hn : 0 < n) (hm : 0 < m) (h : 1 ≤ narrow*m) (hq : Damped q) :
    mass n (fun i => mass m (fun j =>
      share (1/4) i n * angular q m ((i:ℝ)/n) j)) ≤ (1/4:ℝ) := by
  refine le_trans (mass_mono (g := fun i => (1/16)*share (1/4) i n) ?_) ?_
  · intro i hi v
    rw [mass_mul, mul_comm (1/16:ℝ)]
    exact mul_le_mul_of_nonneg_left (inner_bound hm h hq (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast v.le))) (share_nonneg _ _ _)
  rw [mass_mul]
  linarith only [share_mass (by norm_num : (0:ℝ) < 1/4) hn]

end Variation.Gap
