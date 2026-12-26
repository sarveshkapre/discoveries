module

public import Enumeration

@[expose] public section

open scoped Zsqrtd

namespace Cloitre

def det {m : ℤ} (p q : ℤ√m) : ℤ := p.re * q.im - p.im * q.re

private theorem mixed_norm_independent {m : ℤ} (hm : 2 ≤ m) {p q : ℤ√m}
    (hp : Admissible p) (hq : Admissible q) (hx : 0 < p.re) (hy : 0 < q.re)
    (h : (m - 1) * q.re ^ 2 = (2 * m - 1) * p.re ^ 2) : False := by
  have hc : IsCoprime (m - 1) (2 * m - 1) := ⟨-2, 1, by ring⟩
  have hR : ((m : ℚ) - 1) * (q.re : ℚ) ^ 2 = (2 * (m : ℚ) - 1) * (p.re : ℚ) ^ 2 := by
    exact_mod_cast h
  have hX : (p.re : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hS : IsSquare ((m - 1) * (2 * m - 1)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨((m : ℚ) - 1) * (q.re : ℚ) / (p.re : ℚ), ?_⟩
    push_cast
    field_simp [hX]
    linear_combination -((m : ℚ) - 1) * hR
  obtain ⟨s, hs⟩ := hS
  have hSq : (m - 1) * (2 * m - 1) = s ^ 2 := by simpa only [pow_two] using hs
  obtain ⟨a, ha⟩ := Int.sq_of_isCoprime hc hSq
  obtain ⟨b, hb⟩ := Int.sq_of_isCoprime hc.symm (by rwa [mul_comm])
  let A := |a|
  let B := |b|
  have hA0 : 0 ≤ A := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have hA : A ^ 2 = m - 1 := by
    dsimp [A]
    rw [sq_abs]
    rcases ha with H | H
    · exact H.symm
    · nlinarith [sq_nonneg a]
  have hB : B ^ 2 = 2 * m - 1 := by
    dsimp [B]
    rw [sq_abs]
    rcases hb with H | H
    · exact H.symm
    · nlinarith [sq_nonneg b]
  have hAB : A < B := by
    by_contra! hc'
    nlinarith only [hA, hB, hm, pow_le_pow_left₀ hB0 hc' 2]
  have hBm : B < m := by
    by_contra! hc'
    have hm' : 0 ≤ m := by omega
    have hM : 0 < (m - 1) ^ 2 := pow_pos (by omega) _
    nlinarith only [pow_le_pow_left₀ hm' hc' 2, hB, hM]
  have hprod : A * q.re = B * p.re := by
    have heq : (A * q.re) ^ 2 = (B * p.re) ^ 2 := by rw [mul_pow, mul_pow, hA, hB, h]
    have hfac : (A * q.re - B * p.re) * (A * q.re + B * p.re) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hfac with H | H
    · omega
    · have hBpos : 0 < B := hA0.trans_lt hAB
      linarith only [H, mul_nonneg hA0 hy.le, mul_pos hBpos hx]
  obtain ⟨i, hi⟩ := hp.1
  obtain ⟨j, hj⟩ := hq.1
  have hdvd : m ∣ B - A := ⟨B * i - A * j, by
    linear_combination hprod + B * hi - A * hj⟩
  have hle := Int.le_of_dvd (sub_pos.mpr hAB) hdvd
  omega

theorem det_ne_zero {m : ℤ} (hm : 2 ≤ m) {p q : ℤ√m}
    (hp : Admissible p) (hq : Admissible q) (hx : 0 < p.re) (hxy : p.re < q.re) :
    det p q ≠ 0 := by
  intro hd
  have hy := hx.trans hxy
  have heq : p.re * q.im = p.im * q.re := sub_eq_zero.mp hd
  have hs : (p.re * q.im) ^ 2 = (p.im * q.re) ^ 2 := congrArg (· ^ 2) heq
  have hn : (-p.norm) * q.re ^ 2 = (-q.norm) * p.re ^ 2 := by
    rw [norm_eq_gap, norm_eq_gap, neg_neg, neg_neg, normGap, normGap]
    linear_combination -m * hs
  have hlt := pow_lt_pow_left₀ hxy hx.le (by norm_num : (2 : ℕ) ≠ 0)
  rcases hp.2 with hp' | hp' <;> rcases hq.2 with hq' | hq'
  · simp only [hp', hq', neg_neg] at hn
    exact (mul_lt_mul_of_pos_left hlt (by omega : 0 < m - 1)).ne hn.symm
  · simp only [hp', hq', neg_neg] at hn
    exact mixed_norm_independent hm hp hq hx hy hn
  · simp only [hp', hq', neg_neg] at hn
    exact mixed_norm_independent hm hq hp hy hx hn.symm
  · simp only [hp', hq', neg_neg] at hn
    exact (mul_lt_mul_of_pos_left hlt (by omega : 0 < 2 * m - 1)).ne hn.symm

theorem det_unit {m : ℤ} (u : Pell.Solution₁ m) (p q : ℤ√m) :
    det ((u : ℤ√m) * p) ((u : ℤ√m) * q) = det p q := by
  have hN : (u : ℤ√m).re ^ 2 - m * (u : ℤ√m).im ^ 2 = 1 := u.prop
  unfold det
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  linear_combination (p.re * q.im - p.im * q.re) * hN

namespace OrbitOrder

variable {m : ℤ} {hm : 2 ≤ m} (e : OrbitOrder m hm)

theorem re_pos (hns : ¬ IsSquare m) (k : ℕ) : 0 < (e.point k).re := by
  have hn := (e.term_isTerm hns k).1
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ e.term k by omega) (show 0 ≤ m by omega)
  linarith only [h, e.re_eq k, hm]

theorem lag_recurrence : ∃ c : ℤ, ∀ k : ℕ,
    e.term (k + e.period + e.period) = 2 * e.unit.x * e.term (k + e.period) - e.term k + c := by
  obtain ⟨q, hq⟩ := e.unit_residue
  refine ⟨-2 * q, ?_⟩
  intro k
  let U : ℤ√m := ↑e.unit
  have hN : U.re ^ 2 - m * U.im ^ 2 = 1 := e.unit.prop
  have hP : (U * (U * e.point k)).re + (e.point k).re = 2 * U.re * (U * e.point k).re := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    linear_combination -(e.point k).re * hN
  have hU : U.re = e.unit.x := rfl
  rw [hU] at hP
  change ((e.unit : ℤ√m) * ((e.unit : ℤ√m) * e.point k)).re + (e.point k).re =
    2 * e.unit.x * ((e.unit : ℤ√m) * e.point k).re at hP
  rw [← e.translate k, ← e.translate (k + e.period)] at hP
  apply mul_left_cancel₀ (show m ≠ 0 by omega)
  linear_combination hP - e.re_eq (k + e.period + e.period) - e.re_eq k +
    (2 * e.unit.x) * e.re_eq (k + e.period) - 2 * hq

def prevCoeff (gap k : ℕ) : ℚ :=
  (det (e.point k) (e.point (k + gap + 1)) : ℚ) / (det (e.point k) (e.point (k + gap)) : ℚ)

def olderCoeff (gap k : ℕ) : ℚ :=
  (det (e.point (k + gap + 1)) (e.point (k + gap)) : ℚ) /
    (det (e.point k) (e.point (k + gap)) : ℚ)

def constant (gap k : ℕ) : ℚ := (1 - e.prevCoeff gap k - e.olderCoeff gap k) / (m : ℚ)

theorem prevCoeff_periodic (gap : ℕ) : Function.Periodic (e.prevCoeff gap) e.period := by
  intro k
  have h (i : ℕ) : e.point (k + e.period + i) = (e.unit : ℤ√m) * e.point (k + i) := by
    rw [Nat.add_right_comm, e.translate]
  simp only [prevCoeff, Nat.add_assoc _ gap, e.translate, h, det_unit]

theorem olderCoeff_periodic (gap : ℕ) : Function.Periodic (e.olderCoeff gap) e.period := by
  intro k
  have h (i : ℕ) : e.point (k + e.period + i) = (e.unit : ℤ√m) * e.point (k + i) := by
    rw [Nat.add_right_comm, e.translate]
  simp only [olderCoeff, Nat.add_assoc _ gap, e.translate, h, det_unit]

theorem constant_periodic (gap : ℕ) : Function.Periodic (e.constant gap) e.period := by
  intro k
  simp only [constant, e.prevCoeff_periodic gap k, e.olderCoeff_periodic gap k]

private theorem det_cast_ne_zero (hns : ¬ IsSquare m) {i j : ℕ} (hij : i < j) :
    (det (e.point i) (e.point j) : ℚ) ≠ 0 := by
  exact_mod_cast det_ne_zero hm (e.admissible i) (e.admissible j) (e.re_pos hns i)
    (e.increasing hij)

theorem olderCoeff_ne_zero (hns : ¬ IsSquare m) {gap : ℕ} (hgap : 0 < gap) (k : ℕ) :
    e.olderCoeff gap k ≠ 0 := by
  have hNum := e.det_cast_ne_zero hns (Nat.lt_succ_self (k + gap))
  have hSwap : det (e.point (k + gap + 1)) (e.point (k + gap)) =
      -det (e.point (k + gap)) (e.point (k + gap + 1)) := by unfold det; ring
  unfold olderCoeff
  rw [hSwap, Int.cast_neg]
  exact div_ne_zero (neg_ne_zero.mpr hNum) (e.det_cast_ne_zero hns (by omega))

theorem re_recurrence (hns : ¬ IsSquare m) {gap : ℕ} (hgap : 0 < gap) (k : ℕ) :
    ((e.point (k + gap + 1)).re : ℚ) = e.prevCoeff gap k * ((e.point (k + gap)).re : ℚ) +
      e.olderCoeff gap k * ((e.point k).re : ℚ) := by
  have hn := e.det_cast_ne_zero hns (show k < k + gap by omega)
  unfold prevCoeff olderCoeff
  field_simp [hn]
  unfold det
  push_cast
  ring

theorem affine_recurrence (hns : ¬ IsSquare m) {gap : ℕ} (hgap : 0 < gap) (k : ℕ) :
    (e.term (k + gap + 1) : ℚ) = e.prevCoeff gap k * (e.term (k + gap) : ℚ) +
      e.olderCoeff gap k * (e.term k : ℚ) + e.constant gap k := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hR (i : ℕ) : ((e.point i).re : ℚ) + 1 = (m : ℚ) * (e.term i : ℚ) := by
    exact_mod_cast e.re_eq i
  have hc : (m : ℚ) * e.constant gap k = 1 - e.prevCoeff gap k - e.olderCoeff gap k := by
    unfold constant
    field_simp [hm0]
  apply mul_left_cancel₀ hm0
  linear_combination -hR (k + gap + 1) + e.prevCoeff gap k * hR (k + gap) +
    e.olderCoeff gap k * hR k - hc + e.re_recurrence hns hgap k

end OrbitOrder

/-- For every nonsquare parameter, the increasing positive solution sequence satisfies
an affine recurrence of order two with periodic rational coefficients from its third term. -/
theorem periodic_order_two {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) :
    ∃ (L : ℕ) (a : ℕ → ℤ) (b c d : ℕ → ℚ),
      0 < L ∧ StrictMono a ∧ (∀ n : ℤ, n ∈ Set.range a ↔ IsTerm m n) ∧
      Function.Periodic b L ∧ Function.Periodic c L ∧ Function.Periodic d L ∧
      ∀ k : ℕ, (a (k + 2) : ℚ) = b k * (a (k + 1) : ℚ) + c k * (a k : ℚ) + d k := by
  let e := orbitOrder hm hns
  exact ⟨e.period, e.term, e.prevCoeff 1, e.olderCoeff 1, e.constant 1, e.period_pos,
    e.term_strictMono, e.term_range hns, e.prevCoeff_periodic 1, e.olderCoeff_periodic 1,
    e.constant_periodic 1, e.affine_recurrence hns (by decide : 0 < 1)⟩

/-- A single period works for every prescribed recurrence order. -/
theorem periodic_all_orders {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) :
    ∃ (L : ℕ) (a : ℕ → ℤ),
      0 < L ∧ StrictMono a ∧ (∀ n : ℤ, n ∈ Set.range a ↔ IsTerm m n) ∧
      ∀ order : ℕ, 2 ≤ order → ∃ b c d : ℕ → ℚ,
        Function.Periodic b L ∧ Function.Periodic c L ∧ Function.Periodic d L ∧
        ∀ k : ℕ, c k ≠ 0 ∧ (a (k + order) : ℚ) =
          b k * (a (k + order - 1) : ℚ) + c k * (a k : ℚ) + d k := by
  let e := orbitOrder hm hns
  refine ⟨e.period, e.term, e.period_pos, e.term_strictMono, e.term_range hns, ?_⟩
  intro order horder
  let gap := order - 1
  have hg : 0 < gap := by dsimp [gap]; omega
  refine ⟨e.prevCoeff gap, e.olderCoeff gap, e.constant gap, e.prevCoeff_periodic gap,
    e.olderCoeff_periodic gap, e.constant_periodic gap, fun k => ⟨e.olderCoeff_ne_zero hns hg k, ?_⟩⟩
  have h1 : k + gap + 1 = k + order := by dsimp [gap]; omega
  have h2 : k + gap = k + order - 1 := by dsimp [gap]; omega
  have h := e.affine_recurrence hns hg k
  rwa [h1, h2] at h

/-- The recurrence of order `m` for the source's natural periodic-affine interpretation. -/
theorem periodic_order_m {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) :
    ∃ (L : ℕ) (a : ℕ → ℤ) (b c d : ℕ → ℚ),
      0 < L ∧ StrictMono a ∧ (∀ n : ℤ, n ∈ Set.range a ↔ IsTerm m n) ∧
      Function.Periodic b L ∧ Function.Periodic c L ∧ Function.Periodic d L ∧
      ∀ k : ℕ, c k ≠ 0 ∧ (a (k + m.toNat) : ℚ) =
        b k * (a (k + m.toNat - 1) : ℚ) + c k * (a k : ℚ) + d k := by
  obtain ⟨L, a, hL, hInc, hRange, hOrders⟩ := periodic_all_orders hm hns
  obtain ⟨b, c, d, hb, hc, hd, h⟩ := hOrders m.toNat (by omega)
  exact ⟨L, a, b, c, d, hL, hInc, hRange, hb, hc, hd, h⟩

#print axioms periodic_order_two
#print axioms periodic_all_orders
#print axioms periodic_order_m
#print axioms OrbitOrder.lag_recurrence

end Cloitre
