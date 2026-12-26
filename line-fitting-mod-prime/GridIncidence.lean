module

public import LineFitting
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

public section
namespace LineFitting

/-- A family lies on the graph of an affine function iff it is single-valued
and each triple is collinear. This includes empty and one-abscissa families. -/
private theorem affine_criterion {ι K : Type*} [Field K] (x y : ι → K) :
    (∃ a b, ∀ i, y i = a * x i + b) ↔
    (∀ i j, x i = x j → y i = y j) ∧
    (∀ i j k, det (x i) (x j) (x k) (y i) (y j) (y k) = 0) := by
  constructor
  · rintro ⟨a, b, h⟩
    constructor
    · intro i j eq; rw [h i, h j, eq]
    · intro i j k; rw [h i, h j, h k]; unfold det; ring
  · rintro ⟨single, triples⟩
    by_cases distinct : ∃ i j, x i ≠ x j
    · obtain ⟨i, j, ne⟩ := distinct
      let a := (y j - y i) / (x j - x i)
      refine ⟨a, y i - a * x i, fun k => ?_⟩
      have nz : x j - x i ≠ 0 := sub_ne_zero.mpr ne.symm
      have t := triples i j k
      unfold det at t
      dsimp [a]; field_simp [nz]
      linear_combination t
    · rcases isEmpty_or_nonempty ι with empty | inhabited
      · exact ⟨0, 0, fun i => (empty.false i).elim⟩
      · obtain ⟨j⟩ := inhabited
        refine ⟨0, y j, fun i => ?_⟩
        simpa using single i j (by by_contra h; exact distinct ⟨i, j, h⟩)

/-- Grid points in integer coordinates, indexed by an arbitrary type. -/
private theorem bounded_det {ι : Type*} (n : ℤ) (x y : ι → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ n) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ n) (i j k : ι) :
    |det (x i) (x j) (x k) (y i) (y j) (y k)| ≤ n^2 := by
  let v := fun i j k => det (x i) (x j) (x k) (y i) (y j) (y k)
  change |v i j k| ≤ _
  have swap₁ (a b c : ι) : |v a b c| = |v b a c| := by
    have e : v a b c = -v b a c := by dsimp [v, det]; ring
    rw [e, abs_neg]
  have swap₂ (a b c : ι) : |v a b c| = |v a c b| := by
    have e : v a b c = -v a c b := by dsimp [v, det]; ring
    rw [e, abs_neg]
  have sorted (a b c : ι) (h : x a ≤ x b) (h' : x b ≤ x c) : |v a b c| ≤ n^2 :=
    determinant_bound (hx a).1 h h' (hx c).2 (hy a) (hy b) (hy c)
  rcases le_total (x i) (x j) with ij | ji
  · rcases le_total (x j) (x k) with jk | kj
    · exact sorted i j k ij jk
    · rw [swap₂ i j k]
      rcases le_total (x i) (x k) with ik | ki
      · exact sorted i k j ik kj
      · rw [swap₁ i k j]; exact sorted k i j ki ij
  · rw [swap₁ i j k]
    rcases le_total (x i) (x k) with ik | ki
    · exact sorted j i k ji ik
    · rw [swap₂ j i k]
      rcases le_total (x j) (x k) with jk | kj
      · exact sorted j k i jk ki
      · rw [swap₁ j k i]; exact sorted k j i kj ji

/-- A set of points in the n by n integer grid admits one affine fit over
the rationals exactly when it admits one modulo any prime p > n². Applied
to every subset, this also gives equality of best nonnegative weighted fits. -/
theorem affine_fit_iff {ι : Type*} {n : ℤ} (hn : 1 ≤ n) (p : ℕ) [Fact p.Prime]
    (hp : n^2 < (p : ℤ)) (x y : ι → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ n) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ n) :
    (∃ a b : ℚ, ∀ i, (y i : ℚ) = a * (x i : ℚ) + b) ↔
    (∃ a b : ZMod p, ∀ i, (y i : ZMod p) = a * (x i : ZMod p) + b) := by
  have zero (z : ℤ) (hz : |z| < (p : ℤ)) : ((z : ℚ) = 0) ↔ ((z : ZMod p) = 0) := by
    rw [Int.cast_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun e => e ▸ dvd_zero _, fun h => Int.eq_zero_of_abs_lt_dvd h hz⟩
  have coord (v : ι → ℤ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ n) (i j : ι) :
      ((v i : ℚ) = (v j : ℚ)) ↔ ((v i : ZMod p) = (v j : ZMod p)) := by
    have h : |v i - v j| ≤ n := by rw [abs_le]; have := hv i; have := hv j; omega
    have nn : n ≤ n^2 := by nlinarith
    simpa [Int.cast_sub, sub_eq_zero] using zero (v i - v j) (lt_of_le_of_lt (le_trans h nn) hp)
  have triangle (i j k : ι) := zero _ (lt_of_le_of_lt (bounded_det n x y hx hy i j k) hp)
  simp only [det, Int.cast_sub, Int.cast_add, Int.cast_mul] at triangle
  rw [affine_criterion, affine_criterion]
  constructor
  · rintro ⟨s, t⟩
    exact ⟨fun i j h => (coord y hy i j).mp (s i j ((coord x hx i j).mpr h)),
      fun i j k => (triangle i j k).mp (t i j k)⟩
  · rintro ⟨s, t⟩
    exact ⟨fun i j h => (coord y hy i j).mpr (s i j ((coord x hx i j).mp h)),
      fun i j k => (triangle i j k).mpr (t i j k)⟩

/-- The weighted agreement of a line with a finite family. -/
noncomputable def score {ι K W : Type*} [Field K] [AddCommMonoid W]
    (s : Finset ι) (x y : ι → ℤ) (w : ι → W) (a b : K) : W := by
  classical
  exact ∑ i ∈ s, if (y i : K) = a * (x i : K) + b then w i else 0

/-- A field that can fit every matched subfamily can attain at least the
same score for nonnegative weights. -/
private theorem transfer_score {ι K L W : Type*} [Field K] [Field L]
    [AddCommMonoid W] [PartialOrder W] [IsOrderedAddMonoid W]
    (s : Finset ι) (x y : ι → ℤ) (w : ι → W) (hw : ∀ i, 0 ≤ w i)
    (a b : K)
    (fit : ∀ (T : Set ι), (∃ a b : K, ∀ i : T, (y i : K) = a * (x i : K) + b) →
                           (∃ c d : L, ∀ i : T, (y i : L) = c * (x i : L) + d)) :
    ∃ c d : L, score s x y w a b ≤ score s x y w c d := by
  classical
  let T : Set ι := {i | (y i : K) = a * (x i : K) + b}
  obtain ⟨c, d, h⟩ := fit T ⟨a, b, fun i => i.property⟩
  refine ⟨c, d, Finset.sum_le_sum fun i _ => ?_⟩
  by_cases hit : (y i : K) = a * (x i : K) + b
  · simp [hit, h ⟨i, hit⟩]
  · simp only [hit, ite_false]
    split <;> simp [hw]

/-- Rational and modular lines attain exactly the same agreement thresholds
on every finite weighted grid family. Real probabilities are allowed. -/
theorem weighted_agreement_iff {ι W : Type*}
    [AddCommMonoid W] [PartialOrder W] [IsOrderedAddMonoid W]
    {n : ℤ} (hn : 1 ≤ n) (p : ℕ) [Fact p.Prime] (hp : n^2 < (p : ℤ))
    (s : Finset ι) (x y : ι → ℤ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ n)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ n) (w : ι → W) (hw : ∀ i, 0 ≤ w i) (t : W) :
    (∃ a b : ℚ, t ≤ score s x y w a b) ↔
    (∃ c d : ZMod p, t ≤ score s x y w c d) := by
  have fit (T : Set ι) := affine_fit_iff hn p hp (fun i : T => x i) (fun i : T => y i)
    (fun i => hx i) (fun i => hy i)
  constructor
  · rintro ⟨a, b, ht⟩
    obtain ⟨c, d, h⟩ := transfer_score s x y w hw a b (fun T => (fit T).mp)
    exact ⟨c, d, ht.trans h⟩
  · rintro ⟨c, d, ht⟩
    obtain ⟨a, b, h⟩ := transfer_score s x y w hw c d (fun T => (fit T).mpr)
    exact ⟨a, b, ht.trans h⟩

#print axioms affine_fit_iff
#print axioms weighted_agreement_iff
end LineFitting
