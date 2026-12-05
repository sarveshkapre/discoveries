import Statement
import CircleFourSampleBound
import CircleEntropyCertificate

namespace CircleFiniteProbability

open scoped BigOperators
open CircleAccessSymmetry CircleAccess

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  {V : Fin 8 → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem entropy_eq_on_support {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (p : Law Ω) (f : Ω → A) (g : Ω → B)
    (h : ∀ v w : Ω, 0 < p.weight v → 0 < p.weight w → (f v = f w ↔ g v = g w)) :
    p.entropy f = p.entropy g := by
  rw [Law.entropy_expected, Law.entropy_expected]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  by_cases zero : p.weight w = 0
  · simp [zero]
  have wpos := lt_of_le_of_ne (p.nonneg w) (Ne.symm zero)
  have weights : (p.map f).weight (f w) = (p.map g).weight (g w) := by
    simp only [Law.map, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases vz : p.weight v = 0
    · simp [vz]
    have vpos := lt_of_le_of_ne (p.nonneg v) (Ne.symm vz)
    by_cases he : f v = f w
    · simp [he, (h v w vpos wpos).mp he]
    · have hn : g v ≠ g w := (h v w vpos wpos).not.mp he
      simp [he, hn]
  rw [weights]

private theorem entropy_uniform {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (p : Law Ω) (f : Ω → A)
    (hu : ∀ x : A, (p.map f).weight x = (Fintype.card A : ℝ)⁻¹) :
    p.entropy f = Real.log (Fintype.card A) := by
  have hp : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [Law.entropy, hu, Real.log_inv, mul_neg, Finset.sum_neg_distrib, neg_neg,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

private theorem joint_mask : ∀ m : Fin 128,
    coalition (m.val + 128) = coalition m.val ∪ {7} := by
  decide +kernel

private theorem exactAccess_of_perfect (p : Law Ω) (x : ∀ i, Ω → V i)
    (hp : PerfectCircleLaw p x) : ExactAccess (profile p x) := by
  intro m
  let shareView := observe x (coalition m.val)
  let withSecret := fun w => (shareView w, x 7 w)
  have hj : profile p x (coalition (m.val + 128)) = p.entropy withSecret := by
    rw [joint_mask, profile_union]
    apply p.entropy_eq_of_fibers
    intro v w
    simp only [withSecret, shareView, Prod.mk.injEq, observe_eq_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁, h₂ 7 rfl⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁, fun i hi => hi.symm ▸ h₂⟩
  rw [hj, show coalition 128 = {7} by decide, profile_singleton]
  change p.entropy withSecret =
    p.entropy shareView + if CircleAccess.qualified m.val then 0 else p.entropy (x 7)
  by_cases bit : CircleAccess.qualified m.val = true
  · rw [if_pos bit, add_zero]
    apply entropy_eq_on_support p
    intro v w hv hw
    change (shareView v, x 7 v) = (shareView w, x 7 w) ↔ _
    rw [Prod.mk.injEq]
    exact ⟨And.left, fun h => ⟨h,hp.recover m bit v w hv hw h⟩⟩
  · rw [if_neg bit]
    have bad : CircleAccess.qualified m.val = false := Bool.eq_false_of_not_eq_true bit
    have law : p.map withSecret = (p.map shareView).extend (fun _ => p.map (x 7)) := by
      apply Law.extWeights
      funext row
      exact hp.privateView m bad row.1 row.2
    rw [← show (p.map withSecret).entropy id = p.entropy withSecret from p.entropy_map _ id,
      law, Law.entropy_extend]
    simp only [Law.entropy_map, Function.id_comp, ← Finset.sum_mul, (p.map shareView).total, one_mul]

/-- For every perfect sharing law with the specified finite alphabets, any
upper bound on the log-size of the seven share alphabets must be at least
50/33 times the log-size of the secret alphabet. -/
theorem perfect_circle_lower (p : Law Ω) (x : ∀ i, Ω → V i) (hp : PerfectCircleLaw p x)
    (largest : ℝ) (caps : ∀ i : Fin 8, i.val < 7 → Real.log (Fintype.card (V i)) ≤ largest) :
    50 * Real.log (Fintype.card (V 7)) ≤ 33 * largest := by
  let h := profile p x
  have hh : CircleInformation.IsShannon h := profile_shannon p x
  have ha : ExactAccess h := exactAccess_of_perfect p x hp
  have hc : ValidSampleSlack h := by
    intro a b c d e t
    have hcut := fourSamples_valid p x a b c d e t
    exact sub_nonneg.mpr hcut
  have ce := certify_sym h hh ha hc
  rw [sym_secret] at ce
  have secret : h (coalition 128) = Real.log (Fintype.card (V 7)) := by
    letI : Nonempty (V 7) := ⟨x 7 (Classical.choice ‹Nonempty Ω›)⟩
    rw [show coalition 128 = {7} by decide]
    change profile p x {7} = _
    rw [profile_singleton]
    exact entropy_uniform p (x 7) hp.uniformSecret
  have scl := sym_share_le h largest (fun i hi => by
    letI : Nonempty (V i) := ⟨x i (Classical.choice ‹Nonempty Ω›)⟩
    change profile p x {i} ≤ largest
    rw [profile_singleton]
    exact (p.entropy_le_log_card (x i)).trans (caps i hi))
  rw [secret] at ce
  linarith

theorem perfect_circle_ratio (p : Law Ω) (x : ∀ i, Ω → V i) (hp : PerfectCircleLaw p x)
    (largest : ℝ) (caps : ∀ i : Fin 8, i.val < 7 → Real.log (Fintype.card (V i)) ≤ largest)
    (meaningful : 1 < Fintype.card (V 7)) :
    (50 / 33 : ℝ) ≤ largest / Real.log (Fintype.card (V 7)) := by
  have positive : 0 < Real.log (Fintype.card (V 7)) := by
    apply Real.log_pos
    exact_mod_cast meaningful
  rw [le_div_iff₀ positive]
  have h := perfect_circle_lower p x hp largest caps
  linarith

theorem circleLowerBound : CircleLowerBound := by
  intro Ω _ _ _ V _ _ p x hp largest caps meaningful
  exact perfect_circle_ratio p x hp largest caps meaningful

/-- Comparison with the published line ratio for the same seven seats.
The uniform margin survives taking an infimum over circle schemes. -/
theorem circle_line_gap (p : Law Ω) (x : ∀ i, Ω → V i) (hp : PerfectCircleLaw p x)
    (largest : ℝ) (caps : ∀ i : Fin 8, i.val < 7 → Real.log (Fintype.card (V i)) ≤ largest)
    (meaningful : 1 < Fintype.card (V 7)) :
    (1 / 66 : ℝ) ≤ largest / Real.log (Fintype.card (V 7)) - 3 / 2 := by
  linarith [perfect_circle_ratio p x hp largest caps meaningful]

#print axioms circleLowerBound
#print axioms circle_line_gap

end CircleFiniteProbability
