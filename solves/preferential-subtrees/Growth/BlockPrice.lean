import Growth.Total
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# How much can a block of matched endpoints earn?

Group the endpoints of one rule by upper bounds on their time vectors.
Continue at every endpoint that fits. After r repetitions the total
time depends only on how often each type occurs. This gives polynomially
many time vectors, even if the number of paths grows exponentially.
The argument requires neither a common mean time nor independent types.
-/

open Finset Real
open scoped NNReal
noncomputable section
namespace PA.Frontier

variable {I : Type*} [Fintype I] {k : ℕ} [NeZero k] {α : ℝ}

omit [NeZero k] in
theorem average_add (x y : Budget k) : average (x+y) = average x + average y := by
  simp only [average, Pi.add_apply, NNReal.coe_add, sum_add_distrib, add_div]

open Classical in
/-- A finite-type block. Its endpoints have expected counts m and
upper times t. After paying a time bound, graft a fresh optimal
continuation at each retained endpoint. -/
structure Program (F : Mean k α) (I : Type*) [Fintype I] where
  depth : ℕ
  m : I → ℝ
  nonneg : ∀ i, 0 ≤ m i
  t : I → Budget k
  continueAt : ∀ (h : ℕ) (u : Budget k),
    ∑ i : I, (if t i ≤ u then m i * F.value h (u - t i) else 0) ≤
      F.value (h + depth) u

namespace Program

open Classical in
def totals (t : I → Budget k) (r : ℕ) : Finset (Budget k) :=
  univ.image fun c : I → Fin (r+1) => ∑ i : I, (c i : ℕ) • t i

omit [NeZero k] in
theorem totals_card (t : I → Budget k) (r : ℕ) :
    (totals t r).card ≤ (r+1) ^ Fintype.card I := by
  classical
  unfold totals
  exact card_image_le.trans (by simp)

omit [NeZero k] in
theorem totals_zero (t : I → Budget k) : (0 : Budget k) ∈ totals t 0 := by
  classical
  exact mem_image.mpr ⟨fun _ => 0, mem_univ _, by simp⟩

omit [NeZero k] in
theorem totals_add (t : I → Budget k) (r : ℕ) (i : I) {u : Budget k}
    (hu : u ∈ totals t r) : u + t i ∈ totals t (r+1) := by
  classical
  obtain ⟨c, _, rfl⟩ := mem_image.mp hu
  let d := fun j : I => (⟨(c j : ℕ) + if j = i then 1 else 0, by
    have := (c j).isLt
    split <;> omega⟩ : Fin (r+2))
  refine mem_image.mpr ⟨d, mem_univ _, ?_⟩
  simp only [d, add_smul, sum_add_distrib, ite_smul, one_smul, zero_smul]
  simp

private theorem polynomial {x : ℝ} (d : ℕ) (h : ∀ r : ℕ, x^r ≤ ((r:ℝ)+1)^d) : x ≤ 1 := by
  by_contra! ht
  have pos : 0 < x := zero_lt_one.trans ht
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt d ht).const_mul (2^d)
  obtain ⟨r, hn, hr⟩ := ((lim.eventually_lt_const (u := 1) (by simp)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), ← mul_pow] at hn
  have le : (r:ℝ)+1 ≤ 2 * r := by linarith [show (1:ℝ) ≤ r by exact_mod_cast hr]
  exact (not_le.mpr hn) ((h r).trans (pow_le_pow_left₀ (by positivity) le d))

variable {F : Mean k α} (P : Program F I)

def price (g : ℝ) := ∑ i, P.m i * exp (-(g * average (P.t i)))

private def mass (r : ℕ) :=
  ∑ u ∈ totals P.t r, F.value (r*P.depth) u * exp (-(F.gamma * average u))

private theorem initial : 1 ≤ P.mass 0 := by
  have le := single_le_sum (f := fun u => F.value (0*P.depth) u * exp (-(F.gamma * average u)))
    (fun u _ => mul_nonneg (F.nonneg _ _) (exp_pos _).le) (totals_zero P.t)
  simpa [mass, F.initial, average] using le

private theorem upper (r : ℕ) : P.mass r ≤ ((r:ℝ)+1)^(Fintype.card I) := by
  have term (u : Budget k) : F.value (r*P.depth) u * exp (-(F.gamma * average u)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    exact F.le_exp_average _ _
  apply le_trans (sum_le_card_nsmul _ _ 1 (fun u _ => term u))
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast totals_card P.t r

/-- Moving a full table of continuation budgets by tᵢ carries all its
mass into the next table. Add the contributions before using feasibility. -/
private theorem advance (r : ℕ) : P.price F.gamma * P.mass r ≤ P.mass (r+1) := by
  classical
  let d := r*P.depth
  let T := totals P.t (r+1)
  let v := fun u : Budget k => exp (-(F.gamma * average u))
  let f := fun i u => (if P.t i ≤ u then P.m i * F.value d (u - P.t i) else 0) * v u
  have pos (i : I) (u : Budget k) : 0 ≤ f i u := by
    apply mul_nonneg _ (exp_pos _).le
    split
    · exact mul_nonneg (P.nonneg _) (F.nonneg _ _)
    · exact le_rfl
  have charge (i : I) : P.m i * v (P.t i) * P.mass r ≤ ∑ u ∈ T, f i u := by
    have sub : (totals P.t r).image (fun u => u + P.t i) ⊆ T :=
      image_subset_iff.mpr fun _ hu => totals_add _ _ _ hu
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => pos i u))
    rw [sum_image (fun _ _ _ _ he => add_right_cancel he), mass, mul_sum]
    apply sum_le_sum
    intro u _
    have h : P.t i ≤ u + P.t i := le_add_self
    have shift : u + P.t i - P.t i = u := by
      ext j
      simp
    simp only [v, f, if_pos h, shift, average_add, mul_add, neg_add,
      exp_add, d]
    exact le_of_eq (by ring)
  rw [price, sum_mul]
  apply le_trans (sum_le_sum (fun i _ => charge i))
  rw [sum_comm, mass, Nat.succ_mul]
  apply sum_le_sum
  intro u _
  unfold f
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (P.continueAt d u) (exp_pos _).le

/-- At the variational rate every feasible block has expected
discounted weight at most one. -/
theorem fair : P.price F.gamma ≤ 1 := by
  apply polynomial (Fintype.card I)
  intro r
  have pos : 0 ≤ P.price F.gamma := sum_nonneg fun i _ => mul_nonneg (P.nonneg _) (exp_pos _).le
  refine le_trans ?_ (P.upper r)
  induction r with
  | zero => rw [pow_zero]; exact P.initial
  | succ r ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih pos).trans (P.advance r)

/-- One block admitting a profitable exchange at g proves strict gain. -/
theorem beats {g : ℝ} (gain : 1 < P.price g) : g < F.gamma := by
  by_contra! h
  have le : P.price g ≤ P.price F.gamma := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg _)
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h
      (by unfold average; positivity)))
  exact (not_le.mpr gain) (le.trans P.fair)

/-- A single stopping budget, without any classification of its endpoints. -/
def fixed (F : Mean k α) (b : ℕ) (t : Budget k) : Program F (Fin 1) where
  depth := b
  m _ := F.value b t
  nonneg _ := F.nonneg _ _
  t _ := t
  continueAt h u := by
    classical
    rw [Fin.sum_univ_one]
    split
    · rename_i ht
      have eq : t + (u-t) = u := by
        funext i
        exact add_tsub_cancel_of_le (ht i)
      have le := F.concatenate b h t (u-t)
      rwa [eq, Nat.add_comm] at le
    · exact F.nonneg _ _

/-- Conversely every smaller price admits a profitable finite program.
The threshold is unchanged by allowing many time types. -/
theorem profitable (F : Mean k α) (g : ℝ) :
    g < F.gamma ↔ ∃ n, ∃ P : Program F (Fin n), 1 < P.price g := by
  constructor
  · intro h
    obtain ⟨b, t, _, ht, hp, a⟩ := F.exists_block h
    refine ⟨1, fixed F b (diagonal k t), ?_⟩
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    have avg : average (diagonal k t) = (t:ℝ) := by
      simp [average, diagonal, hk.ne']
    rw [price, Fin.sum_univ_one]
    change 1 < F.value b (diagonal k t) * exp (-(g * average (diagonal k t)))
    rw [avg, exp_neg, ← div_eq_mul_inv, one_lt_div (exp_pos _)]
    exact (Real.lt_log_iff_exp_lt (zero_lt_one.trans hp)).mp ((lt_div_iff₀ ht').mp a)
  · rintro ⟨_, Q, h⟩
    exact Q.beats h

end Program
end PA.Frontier
