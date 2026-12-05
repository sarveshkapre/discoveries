import PrincipalWords
import EntropyProduct
import Mathlib.Analysis.SpecificLimits.Basic

/-! The cone of profiles approximable by positive rescalings of entropy
vectors of finite observation laws. All tolerances are uniform over sets. -/
namespace CsirmazAudit
open Real Filter Topology

def EntropyApproximable {P : Type} [DecidableEq P] (h : Finset P → ℝ) : Prop :=
  ∀ ε > 0, ∃ (scale : ℝ) (D : ObservationLaw P), 0 < scale ∧ ∀ S, |D.profile S / scale - h S| < ε

theorem entropyApproximable_profile {P : Type} [DecidableEq P] (D : ObservationLaw P) :
    EntropyApproximable D.profile :=
  fun ε he ↦ ⟨1, D, one_pos, fun S ↦ by simpa using he⟩

theorem EntropyApproximable.of_near {P : Type} [DecidableEq P] {h : Finset P → ℝ}
    (near : ∀ ε > 0, ∃ g : Finset P → ℝ, EntropyApproximable g ∧ ∀ S, |g S - h S| < ε) :
    EntropyApproximable h := by
  intro ε he
  obtain ⟨g, good, close⟩ := near (ε / 2) (half_pos he)
  obtain ⟨s, D, hs, close'⟩ := good (ε / 2) (half_pos he)
  refine ⟨s, D, hs, fun S ↦ ?_⟩
  have x := abs_lt.mp (close S)
  have y := abs_lt.mp (close' S)
  exact abs_lt.mpr ⟨by linarith [x.1, y.1], by linarith [x.2, y.2]⟩

theorem EntropyApproximable.smul_pos {P : Type} [DecidableEq P] {h : Finset P → ℝ}
    (good : EntropyApproximable h) (c : ℝ) (hc : 0 < c) :
    EntropyApproximable (fun S ↦ c * h S) := by
  intro ε he
  obtain ⟨s, D, hs, near⟩ := good (ε / c) (div_pos he hc)
  refine ⟨s / c, D, div_pos hs hc, fun S ↦ ?_⟩
  have h1 := mul_lt_mul_of_pos_left (near S) hc
  rw [mul_div_cancel₀ _ hc.ne'] at h1
  change |D.profile S / (s/c) - c * h S| < ε
  rw [show D.profile S / (s/c) - c * h S = c * (D.profile S / s - h S) by
    rw [div_div_eq_mul_div]; ring, abs_mul, abs_of_pos hc]
  exact h1

noncomputable def constantObservations (P : Type) : ObservationLaw P where
  Row := Unit
  finiteRow := inferInstance
  law := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp⟩
  Alphabet _ := Unit
  finiteAlphabet _ := inferInstance
  eqAlphabet _ := inferInstance
  coordinate _ _ := ()

theorem constant_profile {P : Type} [DecidableEq P] (S : Finset P) :
    (constantObservations P).profile S = 0 := by
  unfold ObservationLaw.profile
  have atom : margin ((constantObservations P).restrict S) (constantObservations P).law.prob =
      fun _ ↦ 1 := by
    funext v
    have eq : (constantObservations P).restrict S () = v := by
      funext i
      exact @Subsingleton.elim Unit _ _ _
    have : Unique (constantObservations P).Row := inferInstanceAs (Unique Unit)
    unfold margin
    rw [Fintype.sum_unique]
    exact if_pos eq
  simp [atom, entropy]

theorem entropyApproximable_zero {P : Type} [DecidableEq P] :
    EntropyApproximable (fun _ : Finset P ↦ 0) :=
  fun ε he ↦ ⟨1, constantObservations P, one_pos, fun S ↦ by simpa [constant_profile] using he⟩

theorem EntropyApproximable.mul_nonneg {P : Type} [DecidableEq P] {h : Finset P → ℝ}
    (good : EntropyApproximable h) (c : ℝ) (hc : 0 ≤ c) :
    EntropyApproximable (fun S ↦ c * h S) := by
  rcases eq_or_lt_of_le hc with rfl | pos
  · simpa using (entropyApproximable_zero (P := P))
  · exact good.smul_pos c pos

noncomputable def repeatObservations {P : Type} (D : ObservationLaw P) : ℕ → ObservationLaw P
  | 0 => constantObservations P
  | n + 1 => D.prod (repeatObservations D n)

theorem repeat_profile {P : Type} [DecidableEq P] (D : ObservationLaw P) (n : ℕ) (S : Finset P) :
    (repeatObservations D n).profile S = (n : ℝ) * D.profile S := by
  induction n with
  | zero => simp [repeatObservations, constant_profile]
  | succ n ih => simp only [repeatObservations, ObservationLaw.profile_prod, ih, Nat.cast_succ]; ring

theorem EntropyApproximable.add {P : Type} [DecidableEq P] {h g : Finset P → ℝ}
    (hgood : EntropyApproximable h) (ggood : EntropyApproximable g) [Fintype P] :
    EntropyApproximable (fun S ↦ h S + g S) := by
  intro ε he
  obtain ⟨a, X, ha, hx⟩ := hgood (ε / 3) (by positivity)
  obtain ⟨b, Y, hb, hy⟩ := ggood (ε / 3) (by positivity)
  let k (n : ℕ) := ⌈(a / b) * (n : ℝ)⌉₊
  let D (n : ℕ) := (repeatObservations X n).prod (repeatObservations Y (k n))
  have limit (S : Finset P) : Tendsto (fun n ↦ (D n).profile S / ((n : ℝ) * a))
      atTop (𝓝 (X.profile S / a + Y.profile S / b)) := by
    have ratio : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 (a / b)) :=
      (tendsto_nat_ceil_mul_div_atTop (div_nonneg ha.le hb.le)).comp tendsto_natCast_atTop_atTop
    have r := (tendsto_const_nhds (x := X.profile S / a)).add
      (ratio.mul_const (Y.profile S / a))
    have value : a / b * (Y.profile S / a) = Y.profile S / b := by
      field_simp
    rw [value] at r
    refine r.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [ObservationLaw.profile_prod, repeat_profile, repeat_profile]
    field_simp [ha.ne', show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  have near : ∀ᶠ n : ℕ in atTop, ∀ S : Finset P,
      |(D n).profile S / ((n : ℝ) * a) - (X.profile S / a + Y.profile S / b)| < ε / 3 := by
    rw [eventually_all]
    intro S
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (limit S) _ (show 0 < ε / 3 by positivity)
  obtain ⟨n, hn, pos⟩ := (near.and (eventually_gt_atTop (0 : ℕ))).exists
  refine ⟨(n : ℝ) * a, D n, mul_pos (Nat.cast_pos.mpr pos) ha, fun S ↦ ?_⟩
  have u := abs_lt.mp (hn S)
  have v := abs_lt.mp (hx S)
  have w := abs_lt.mp (hy S)
  exact abs_lt.mpr ⟨by linarith [u.1,v.1,w.1], by linarith [u.2,v.2,w.2]⟩

theorem EntropyApproximable.sum {I P : Type} [Fintype P] [DecidableEq P]
    (s : Finset I) (h : I → Finset P → ℝ) (good : ∀ i ∈ s, EntropyApproximable (h i)) :
    EntropyApproximable (fun S ↦ ∑ i ∈ s, h i S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (entropyApproximable_zero (P := P))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (good i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ good j (Finset.mem_insert_of_mem hj)))

private theorem min_close {a b c d ε : ℝ} (left : |a - c| < ε) (right : |b - d| < ε) :
    |min a b - min c d| < ε := by
  have l := abs_lt.mp left
  have r := abs_lt.mp right
  rcases le_total a b with h | h <;> rcases le_total c d with j | j
  · rw [min_eq_left h, min_eq_left j]; exact left
  · rw [min_eq_left h, min_eq_right j]; exact abs_lt.mpr ⟨by linarith [l.1], by linarith [r.2]⟩
  · rw [min_eq_right h, min_eq_left j]; exact abs_lt.mpr ⟨by linarith [r.1], by linarith [l.2]⟩
  · rw [min_eq_right h, min_eq_right j]; exact right

set_option maxHeartbeats 1500000 in
theorem EntropyApproximable.principal {P : Type} [Fintype P] [DecidableEq P] {h : Finset P → ℝ}
    (good : EntropyApproximable h) (p : P) (α : ℝ) (hα : 0 ≤ α) :
    EntropyApproximable (principalProfile h p α) := by
  intro ε he
  obtain ⟨a, X, ha, nearX⟩ := good (ε / 3) (by positivity)
  obtain ⟨d, law, joint⟩ := observation_jointLaw X
  obtain ⟨n, word, hn, nearW⟩ := word_approximates_jointLaw law (ε / 3 * a) (by positivity)
  let profile (S : Finset P) := empiricalEntropy (restrictRow S ∘ word)
  have close (S : Finset P) : |profile S - a * h S| < 2 * (ε / 3 * a) := by
    have h1 := abs_lt.mp (nearX S)
    have h2 := abs_lt.mp ((joint S) ▸ nearW S)
    have lo := (lt_div_iff₀ ha).mp (by linarith [h1.1] : h S - ε / 3 < X.profile S / a)
    have hi := (div_lt_iff₀ ha).mp (by linarith [h1.2] : X.profile S / a < h S + ε / 3)
    exact abs_lt.mpr ⟨by dsimp [profile]; nlinarith [lo,h2.1],
      by dsimp [profile]; nlinarith [hi,h2.2]⟩
  obtain ⟨b, D, hb, near⟩ := principal_word_profile word hn p (a * α) (_root_.mul_nonneg ha.le hα)
    (ε / 3 * a) (by positivity)
  refine ⟨b*a, D, mul_pos hb ha, fun S ↦ ?_⟩
  have transformed : |principalProfile profile p (a * α) S - a * principalProfile h p α S| <
      2 * (ε / 3 * a) := by
    by_cases mem : none ∈ S
    · simp only [principalProfile, if_pos mem, mul_min_of_nonneg _ _ ha.le, mul_add]
      apply min_close (close _)
      rw [add_sub_add_right_eq_sub]
      exact close _
    · simpa only [principalProfile, if_neg mem] using close (oldPart S)
  have hclose := abs_lt.mp transformed
  have hnear := abs_lt.mp (near S)
  rw [← div_div]
  apply abs_lt.mpr
  constructor
  · have l : (principalProfile h p α S - ε) * a < D.profile S / b := by
      nlinarith [hclose.1,hnear.1]
    linarith [(lt_div_iff₀ ha).mpr l]
  · have u : D.profile S / b < (principalProfile h p α S + ε) * a := by
      nlinarith [hclose.2,hnear.2]
    linarith [(div_lt_iff₀ ha).mpr u]

theorem EntropyApproximable.finite_rank {P : Type} [Fintype P] [DecidableEq P]
    (r : Finset P → ℕ) (good : EntropyApproximable (fun S ↦ (r S : ℝ))) :
    FiniteLawRankApproximable r := by
  intro ε he
  obtain ⟨s, D, pos, near⟩ := good ε he
  obtain ⟨a, p, same⟩ := observation_jointLaw D
  refine ⟨a,s,p,pos,fun S ↦ ?_⟩
  rw [same S, ← div_lt_iff₀ pos]
  calc
    |D.profile S - (r S : ℝ) * s| / s = |(D.profile S - (r S : ℝ) * s) / s| := by
      rw [abs_div, abs_of_pos pos]
    _ = |D.profile S / s - (r S : ℝ)| := by rw [sub_div, mul_div_cancel_right₀ _ pos.ne']
    _ < ε := near S

#print axioms EntropyApproximable.add
#print axioms EntropyApproximable.principal
#print axioms EntropyApproximable.finite_rank
end CsirmazAudit
