import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# No uniform gap for a multilinear majorant (MathOverflow 497337)

We use one finite product identity twice. First it interpolates the
vertex inequalities over the cube, as suggested by te4. Then it lets us
choose a family of monomials and estimate the cost of repairing every
missed vertex. No asymptotic independence assumption is needed.
-/

namespace CubeMajorant

open Finset Real Filter Topology

variable {ι : Type*} [DecidableEq ι]

/-- Finite product weights for choosing a subset of U. -/
def weight (p : ι → ℝ) (U S : Finset ι) : ℝ :=
  (∏ i ∈ S, p i) * ∏ i ∈ U \ S, (1 - p i)

lemma weight_nonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (U S : Finset ι) :
    0 ≤ weight p U S :=
  mul_nonneg (prod_nonneg fun i _ => (hp i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2)

lemma average_product (p f g : ι → ℝ) (U : Finset ι) :
    (∑ S ∈ U.powerset, weight p U S * ((∏ i ∈ S, f i) * ∏ i ∈ U \ S, g i)) =
    ∏ i ∈ U, (p i * f i + (1 - p i) * g i) := by
  rw [prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [weight, prod_mul_distrib, prod_mul_distrib]
  ring

lemma total (p : ι → ℝ) (U : Finset ι) : ∑ S ∈ U.powerset, weight p U S = 1 := by
  simpa using average_product p (fun _ => 1) (fun _ => 1) U

lemma contains (p : ι → ℝ) {U B : Finset ι} (hb : B ⊆ U) :
    (∑ S ∈ U.powerset, weight p U S * (if B ⊆ S then 1 else 0)) = ∏ i ∈ B, p i := by
  let g (i : ι) : ℝ := if i ∈ B then 0 else 1
  calc
    _ = ∑ S ∈ U.powerset, weight p U S * ((∏ _ ∈ S, (1 : ℝ)) * ∏ i ∈ U \ S, g i) := by
      refine sum_congr rfl fun S _ => ?_
      by_cases h : B ⊆ S
      · have he : (∏ i ∈ U \ S, g i) = 1 := by
          refine prod_eq_one fun i hi => ?_
          exact if_neg (fun h' => (mem_sdiff.mp hi).2 (h h'))
        simp [h, he]
      · obtain ⟨i, hi, hn⟩ := not_subset.mp h
        have he : (∏ i ∈ U \ S, g i) = 0 :=
          prod_eq_zero (mem_sdiff.mpr ⟨hb hi, hn⟩) (if_pos hi)
        simp [h, he]
    _ = _ := by
      rw [average_product, ← inter_eq_right.mpr hb, ← prod_ite_mem]
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ B <;> simp [g, h]

lemma mean_size (p : ι → ℝ) (U : Finset ι) :
    (∑ S ∈ U.powerset, weight p U S * S.card) = ∑ i ∈ U, p i := by
  calc
    _ = ∑ S ∈ U.powerset, weight p U S * ∑ i ∈ U, (if {i} ⊆ S then 1 else 0) := by
      refine sum_congr rfl fun S hS => ?_
      simp only [singleton_subset_iff, sum_boole, filter_mem_eq_inter,
        inter_eq_right.mpr (mem_powerset.mp hS)]
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      simpa only [prod_singleton] using contains p (singleton_subset_iff.mpr hi)

/-- The number of monomials of A that survive at vertex S. -/
def count (A : Finset (Finset ι)) (S : Finset ι) : ℝ := (A ∩ S.powerset).card

def poly (A : Finset (Finset ι)) (z : ι → ℝ) : ℝ := ∑ B ∈ A, ∏ i ∈ B, z i

noncomputable def target (U : Finset ι) (z : ι → ℝ) : ℝ :=
  √2 * (∏ i ∈ U, ((√2 - 1) * z i + 1)) - (√2 - 1) * ∏ i ∈ U, (1 - z i)

lemma average_count (z : ι → ℝ) {A : Finset (Finset ι)} {U : Finset ι}
    (ha : A ⊆ U.powerset) :
    (∑ S ∈ U.powerset, weight z U S * count A S) = poly A z := by
  have e (S : Finset ι) : count A S = ∑ B ∈ A, (if B ⊆ S then 1 else 0) := by
    simp_rw [← mem_powerset]
    rw [sum_boole, filter_mem_eq_inter, count]
  simp_rw [e, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun B hB => contains z (mem_powerset.mp (ha hB))

noncomputable def demand (s : ℕ) : ℝ := √2 * (√2) ^ s

lemma target_average (U : Finset ι) (z : ι → ℝ) :
    (∑ S ∈ U.powerset, weight z U S *
      (demand S.card - if S = ∅ then √2 - 1 else 0)) = target U z := by
  simp_rw [mul_sub, sum_sub_distrib, demand, ← mul_assoc, mul_comm _ (√2),
    mul_assoc (√2), ← mul_sum]
  have v := average_product z (fun _ => √2) (fun _ => 1) U
  simp only [prod_const, one_pow, mul_one] at v
  rw [v, target]
  congr 1
  · refine congrArg (√2 * ·) (prod_congr rfl fun i _ => ?_)
    ring
  · simp [weight, mul_comm]

/-- The vertex-to-cube implication from te4's comment on the question. -/
theorem interpolate {U : Finset ι} {A : Finset (Finset ι)} (ha : A ⊆ U.powerset)
    (hem : ∅ ∈ A) (hv : ∀ S ∈ U.powerset, S ≠ ∅ → demand S.card ≤ count A S)
    (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) : target U z ≤ poly A z := by
  rw [← target_average, ← average_count z ha]
  refine sum_le_sum fun S hs => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hz _ _)
  by_cases h : S = ∅
  · subst S
    have e : A ∩ (∅ : Finset ι).powerset = {∅} := by ext; simp; aesop
    rw [count, e]
    simp [demand]
  · simpa [h] using hv S hs h

lemma sqrt_bounds : 5 / 4 < √2 ∧ √2 < 3 / 2 := by
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    sqrt_nonneg (2 : ℝ)]

lemma binomial_sum (U : Finset ι) (r : ℝ) :
    (∑ S ∈ U.powerset, r ^ S.card) = (1 + r) ^ U.card := by
  simpa [add_comm] using (prod_add (fun _ => r) (fun _ => 1) U).symm

/-- Choose the empty set with certainty, other sets with geometric weights. -/
noncomputable def chance (l : ℝ) (B : Finset ι) : ℝ :=
  l * (√2 - 1) ^ B.card - if B = ∅ then l - 1 else 0

lemma valid {l : ℝ} (hl : √2 < l) (hu : l ≤ 2) (B : Finset ι) :
    chance l B ∈ Set.Icc 0 1 := by
  by_cases h : B = ∅
  · subst B
    simp [chance]
  rw [chance, if_neg h, sub_zero]
  obtain ⟨h₁, h₂⟩ := sqrt_bounds
  have q : 0 ≤ √2 - 1 := by linarith
  have p : 0 < l := by linarith
  have hB := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have r : (√2 - 1) ^ B.card ≤ (√2 - 1) ^ 1 :=
    pow_le_pow_of_le_one q (by linarith) hB
  rw [pow_one] at r
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left r p.le]⟩

lemma expected (l : ℝ) (S : Finset ι) :
    (∑ B ∈ S.powerset, chance l B) = l * (√2) ^ S.card - (l - 1) := by
  simp only [chance, sum_sub_distrib, ← mul_sum, binomial_sum]
  simp

/-- A finite exponential moment, on any selected set of coordinates. -/
lemma moment {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    {V U : Finset ι} (hv : V ⊆ U) (t : ℝ) :
    (∑ S ∈ U.powerset, weight p U S * exp (-t * (↑(S ∩ V).card : ℝ))) ≤
    exp ((exp (-t) - 1) * ∑ i ∈ V, p i) := by
  let f (i : ι) : ℝ := if i ∈ V then exp (-t) else 1
  have e (S : Finset ι) : exp (-t * (↑(S ∩ V).card : ℝ)) =
      (∏ i ∈ S, f i) * ∏ _ ∈ U \ S, (1 : ℝ) := by
    rw [mul_comm, exp_nat_mul, prod_const_one, mul_one]
    unfold f
    rw [prod_ite_mem, prod_const]
  simp_rw [e, average_product, mul_one]
  rw [mul_sum, exp_sum]
  calc
    _ = ∏ i ∈ V, (p i * f i + (1 - p i)) := by
      symm
      apply prod_subset hv
      intro i _ h
      simp [f, h]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro i hi
        have := (hp i).1
        rw [show f i = exp (-t) from if_pos hi]
        exact add_nonneg (by positivity) (sub_nonneg.mpr (hp i).2)
      intro i hi
      rw [show f i = exp (-t) from if_pos hi]
      linarith [add_one_le_exp ((exp (-t) - 1) * p i)]

/-- If a vertex is deficient, add its entire power set. This also
handles the empty vertex, whose actual demand is only one. -/
noncomputable def patch (A : Finset (Finset ι)) (S : Finset ι) : Finset (Finset ι) :=
  if count A S < demand S.card then S.powerset else ∅

noncomputable def repair (U : Finset ι) (A : Finset (Finset ι)) :=
  A ∪ U.powerset.biUnion (patch A)

lemma patch_subset {S U : Finset ι} (hS : S ∈ U.powerset)
    {A : Finset (Finset ι)} (h : count A S < demand S.card) :
    S.powerset ⊆ repair U A := by
  intro B hB
  exact mem_union_right _ (mem_biUnion.mpr ⟨S, hS, by simpa [patch, h] using hB⟩)

theorem repaired {U : Finset ι} {A : Finset (Finset ι)} (ha : A ⊆ U.powerset)
    (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) : target U z ≤ poly (repair U A) z := by
  apply interpolate _ _ _ z hz
  · apply union_subset ha
    intro B hB
    obtain ⟨S, hS, hb⟩ := mem_biUnion.mp hB
    unfold patch at hb
    split at hb
    · exact mem_powerset.mpr ((mem_powerset.mp hb).trans (mem_powerset.mp hS))
    · simp at hb
  · by_cases he : ∅ ∈ A
    · exact mem_union_left _ he
    have h : count A ∅ < demand 0 := by
      have e : A ∩ (∅ : Finset ι).powerset = ∅ := by ext; simp; aesop
      rw [count, e]
      simp [demand]
    exact patch_subset (mem_powerset.mpr (empty_subset _)) h (mem_powerset.mpr (empty_subset _))
  intro S hS hs
  rcases lt_or_ge (count A S) (demand S.card) with h | h
  · rw [count, inter_eq_right.mpr (patch_subset hS h), card_powerset, demand]
    push_cast
    have s : 1 ≤ #S := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    have r : √2 ≤ (√2) ^ #S := by
      exact le_self_pow₀ (by linarith [sqrt_bounds.1]) (by omega)
    calc
      _ ≤ (√2) ^ #S * (√2) ^ #S := mul_le_mul_of_nonneg_right r (by positivity)
      _ = _ := by rw [← mul_pow, mul_self_sqrt (by norm_num)]
  · exact h.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter
      (subset_union_left (s₁ := A) (s₂ := U.powerset.biUnion (patch A))) Subset.rfl)))

noncomputable def fee (t : ℝ) (A : Finset (Finset ι)) (S : Finset ι) :=
  (2 : ℝ) ^ #S * exp (t * demand #S + -t * count A S)

lemma cost {t : ℝ} (ht : 0 < t) (U : Finset ι) (A : Finset (Finset ι)) :
    ((repair U A).card : ℝ) ≤ A.card + ∑ S ∈ U.powerset, fee t A S := by
  have h := (card_union_le A (U.powerset.biUnion (patch A))).trans
    (Nat.add_le_add_left card_biUnion_le _)
  apply (Nat.cast_le (α := ℝ)).mpr h |>.trans
  push_cast
  refine add_le_add le_rfl (sum_le_sum fun S _ => ?_)
  unfold patch fee
  split
  next h =>
    rw [card_powerset]
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by nlinarith))
  next => simp; positivity

/-- Shortfall per unit of growth in the exponential moment bound. -/
noncomputable def decay (l t : ℝ) := (1 - exp (-t)) * l - t * √2

lemma positive_decay {l t : ℝ} (ht : 0 < t) (hl : (1 + t) * √2 < l) :
    0 < decay l t := by
  have e : exp (-t) * (1 + t) ≤ 1 := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, add_comm 1]
    exact add_one_le_exp _
  have p : 0 < l := lt_trans (by positivity) hl
  apply pos_of_mul_pos_left _ (show 0 ≤ 1 + t by positivity)
  unfold decay
  linarith [mul_le_mul_of_nonneg_right e p.le, mul_lt_mul_of_pos_left hl ht]

/-- The sixth Taylor term gives geometric decay after paying for every
subset of S. The base 1/4 will sum to 5/4, strictly below √2. -/
lemma tail_bound {b : ℝ} (hb : 0 < b) (s : ℕ) :
    2 ^ s * exp (-(b * (√2) ^ s)) ≤ (720 / b ^ 6) * (1 / 4) ^ s := by
  have h := pow_div_factorial_le_exp (b * (√2) ^ s) (by positivity) 6
  have he : (√2) ^ 6 = 8 := by
    change (√2) ^ (2 * 3 : ℕ) = 8
    rw [pow_mul, sq_sqrt (by norm_num)]
    norm_num
  rw [mul_pow, ← pow_mul, mul_comm s 6, pow_mul, he] at h
  norm_num [Nat.factorial] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_div_right_comm (b ^ 6) (8 ^ s) 720, mul_mul_mul_comm, ← mul_pow,
    show (1 / 4 : ℝ) * 8 = 2 by norm_num]
  exact le_of_eq (by field_simp)

noncomputable def factor (l t : ℝ) :=
  exp ((1 - exp (-t)) * (l - 1)) * (720 / decay l t ^ 6)

lemma mean_fee {l t : ℝ} (hl : √2 < l) (hu : l ≤ 2) (hd : 0 < decay l t)
    {S U : Finset ι} (hs : S ⊆ U) :
    (∑ A ∈ U.powerset.powerset, weight (chance l) U.powerset A * fee t A S) ≤
    factor l t * (1 / 4) ^ #S := by
  let c := (1 - exp (-t)) * (l - 1)
  have h := moment (p := chance l) (valid hl hu)
    (show S.powerset ⊆ U.powerset from powerset_mono.mpr hs) t
  rw [expected] at h
  have e (A : Finset (Finset ι)) :
      weight (chance l) U.powerset A * fee t A S =
      2 ^ #S * exp (t * demand #S) *
      (weight (chance l) U.powerset A * exp (-t * count A S)) := by
    rw [fee, exp_add]
    ring
  simp_rw [e, ← mul_sum]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [mul_assoc, ← exp_add]
  have id : t * demand #S + (exp (-t) - 1) * (l * (√2) ^ #S - (l - 1)) =
      c + -(decay l t * (√2) ^ #S) := by
    unfold c decay demand
    ring
  rw [id, exp_add, mul_left_comm, factor, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tail_bound hd #S) (exp_pos _).le

/-- An explicit upper bound on the average size after all repairs. -/
lemma mean_repaired {l t : ℝ} (hl : √2 < l) (hu : l ≤ 2) (ht : 0 < t)
    (hd : 0 < decay l t) (U : Finset ι) :
    (∑ A ∈ U.powerset.powerset, weight (chance l) U.powerset A * (repair U A).card) ≤
    l * (√2) ^ #U + factor l t * (5 / 4) ^ #U := by
  let w := weight (chance l) U.powerset
  calc
    _ ≤ ∑ A ∈ U.powerset.powerset, w A * (A.card + ∑ S ∈ U.powerset, fee t A S) :=
      sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (cost ht U A)
        (weight_nonneg (valid hl hu) _ _)
    _ ≤ _ := by
      unfold w
      simp_rw [mul_add, sum_add_distrib, mean_size, expected, mul_sum]
      apply add_le_add
      · linarith [sqrt_bounds.1]
      rw [sum_comm, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, ← binomial_sum, mul_sum]
      exact sum_le_sum fun S hs => mean_fee hl hu hd (mem_powerset.mp hs)

lemma cheap_family {l t : ℝ} (hl : √2 < l) (hu : l ≤ 2) (ht : 0 < t)
    (hd : 0 < decay l t) (U : Finset ι) :
    ∃ A : Finset (Finset ι), (∀ z, (∀ i, z i ∈ Set.Icc 0 1) → target U z ≤ poly A z) ∧
      (A.card : ℝ) ≤ l * (√2) ^ #U + factor l t * (5 / 4) ^ #U := by
  let C := l * (√2) ^ #U + factor l t * (5 / 4) ^ #U
  by_contra! h
  have hlt : (∑ A ∈ U.powerset.powerset, weight (chance l) U.powerset A * C) <
      ∑ A ∈ U.powerset.powerset, weight (chance l) U.powerset A * (repair U A).card := by
    have hw : ∃ A ∈ U.powerset.powerset, 0 < weight (chance l) U.powerset A := by
      by_contra! hn
      have z := sum_nonpos hn
      rw [total] at z
      norm_num at z
    obtain ⟨A, ha, hw⟩ := hw
    apply Finset.sum_lt_sum
    · intro B hb
      exact mul_le_mul_of_nonneg_left
        (h (repair U B) (repaired (mem_powerset.mp hb))).le (weight_nonneg (valid hl hu) _ _)
    · exact ⟨A, ha, mul_lt_mul_of_pos_left (h (repair U A) (repaired (mem_powerset.mp ha))) hw⟩
  rw [← sum_mul, total, one_mul] at hlt
  exact (not_lt_of_ge (mean_repaired hl hu ht hd U)) hlt

/-- For every proposed gap, all sufficiently large dimensions admit a
zero-one polynomial strictly below the claimed size. -/
theorem counterexamples {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∃ A : Finset (Finset (Fin m)),
      (∀ z, (∀ i, z i ∈ Set.Icc 0 1) → target univ z ≤ poly A z) ∧
      poly A (fun _ => 1) < (√2 + c) * (√2) ^ m := by
  let l := √2 + min (c / 2) (1 / 4)
  have hl : √2 < l := lt_add_of_pos_right _ (by positivity)
  have hu : l ≤ 2 := by unfold l; linarith [sqrt_bounds.2, min_le_right (c / 2) (1 / 4)]
  have gap : 0 < √2 + c - l := by unfold l; linarith [min_le_left (c / 2) (1 / 4)]
  let t := (l - √2) / 2
  have ht : 0 < t := by unfold t; linarith
  have hd : 0 < decay l t := positive_decay ht (by
    nlinarith [sqrt_bounds.2, show 2 * t = l - √2 by unfold t; ring])
  have r : (5 / 4 : ℝ) / √2 < 1 := (div_lt_one (by positivity)).2 sqrt_bounds.1
  have hlim : Tendsto (fun m : ℕ => factor l t * ((5 / 4) / √2) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) r).const_mul
      (factor l t)
  filter_upwards [hlim.eventually (gt_mem_nhds gap)] with m hm
  obtain ⟨A, ha, hsize⟩ := cheap_family hl hu ht hd (univ : Finset (Fin m))
  rw [card_univ, Fintype.card_fin] at hsize
  refine ⟨A, ha, ?_⟩
  change factor l t * ((5 / 4) / √2) ^ m < √2 + c - l at hm
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hm
  simp [poly]
  linarith

/-- Connor's question, with a single constant for all m ≥ 100. -/
theorem no_uniform_gap :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 100 ≤ m → ∀ A : Finset (Finset (Fin m)),
      (∀ z : Fin m → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
        √2 * (∏ i, ((√2 - 1) * z i + 1)) - (√2 - 1) * (∏ i, (1 - z i)) ≤
          ∑ B ∈ A, ∏ i ∈ B, z i) →
      (√2 + c) * (√2) ^ m ≤ poly A (fun _ => 1) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm, A, ha, bad⟩ := ((eventually_ge_atTop 100).and (counterexamples hc)).exists
  exact (not_lt_of_ge (h m hm A ha)) bad

end CubeMajorant
