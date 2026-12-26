module

public import OrbitBlocks

@[expose] public section

open scoped Zsqrtd

namespace Cloitre

/-- A single ordered block of Pell orbits, repeated by multiplication by a fixed unit. -/
structure OrbitOrder (m : ℤ) (hm : 2 ≤ m) where
  period : ℕ
  period_pos : 0 < period
  unit : Pell.Solution₁ m
  unit_residue : m ∣ unit.x - 1
  point : ℕ → ℤ√m
  admissible : ∀ k, Admissible (point k)
  height : ∀ k, (m : ℝ) ≤ value (show 0 ≤ m by omega) (point k)
  increasing : StrictMono fun k => (point k).re
  covers : ∀ z : ℤ√m, Admissible z → (m : ℝ) ≤ value (show 0 ≤ m by omega) z →
    ∃ k, point k = z
  translate : ∀ k, point (k + period) = (unit : ℤ√m) * point k

noncomputable def orbitOrder {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) : OrbitOrder m hm := by
  classical
  let hm0 : 0 ≤ m := by omega
  let unitExists := exists_unit hm hns
  let u := unitExists.choose
  have hU : 1 < value hm0 (u : ℤ√m) := unitExists.choose_spec.1
  have hu : m ∣ u.x - 1 := unitExists.choose_spec.2
  let U := value hm0 (u : ℤ√m)
  have hU0 : 0 < U := lt_trans zero_lt_one hU
  have hMr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hv : Function.Injective (value hm0) := by
    apply Zsqrtd.lift_injective
    intro a ha
    exact hns ⟨a, ha⟩
  letI : LinearOrder (ℤ√m) := LinearOrder.lift' (value hm0) hv
  let hf := band_finite hm hns u
  let s := hf.toFinset
  let L := s.card
  have hL : 0 < L := Finset.card_pos.mpr (hf.toFinset_nonempty.mpr (band_nonempty hm hu hU))
  let e : Fin L ≃o s := s.orderIsoOfFin rfl
  let rem (k : ℕ) : Fin L := ⟨k % L, Nat.mod_lt _ hL⟩
  let b (k : ℕ) : ℤ√m := (e (rem k)).val
  have hb (k : ℕ) : b k ∈ band hm0 u := hf.mem_toFinset.mp (e (rem k)).property
  let p (k : ℕ) : ℤ√m := ((u ^ (k / L) : Pell.Solution₁ m) : ℤ√m) * b k
  have hP (k : ℕ) : Admissible (p k) ∧ (m : ℝ) ≤ value hm0 (p k) :=
    lift_band hm hu hU (hb k) (k / L)
  have hval (k : ℕ) : value hm0 (p k) = U ^ (k / L) * value hm0 (b k) :=
    value_pow_mul hm0 u (b k) (k / L)
  have hinterval (k : ℕ) :
      (m : ℝ) * U ^ (k / L) ≤ value hm0 (p k) ∧
        value hm0 (p k) < (m : ℝ) * U ^ (k / L + 1) := by
    rw [hval k]
    constructor
    · simpa only [mul_comm (m : ℝ)] using
        mul_le_mul_of_nonneg_left (hb k).2.1 (pow_nonneg hU0.le _)
    · calc
        _ < U ^ (k / L) * ((m : ℝ) * U) := mul_lt_mul_of_pos_left (hb k).2.2 (pow_pos hU0 _)
        _ = _ := by rw [pow_succ]; ring
  refine ⟨L, hL, u, hu, p, fun k => (hP k).1, fun k => (hP k).2, ?_, ?_, ?_⟩
  · intro i j hij
    apply re_lt_of_value_lt hm hns (hP i).1 (hP j).1 (hP i).2 (hP j).2
    obtain hq | hq := (Nat.div_le_div_right (c := L) hij.le).lt_or_eq
    · calc
        _ < (m : ℝ) * U ^ (i / L + 1) := (hinterval i).2
        _ ≤ (m : ℝ) * U ^ (j / L) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU.le (by omega)) hMr.le
        _ ≤ _ := (hinterval j).1
    · have hR : rem i < rem j := by
        have hi := Nat.mod_add_div i L
        have hj := Nat.mod_add_div j L
        rw [hq] at hi
        change i % L < j % L
        omega
      have hB : value hm0 (b i) < value hm0 (b j) := e.strictMono hR
      rw [hval i, hval j, hq]
      exact mul_lt_mul_of_pos_left hB (pow_pos hU0 _)
  · intro z hz hheight
    obtain ⟨j, rep, hrep, heq⟩ := normalize hm hu hU hz hheight
    let rep' : s := ⟨rep, hf.mem_toFinset.mpr hrep⟩
    let i : Fin L := e.symm rep'
    let k : ℕ := i.val + j * L
    have hdiv : k / L = j := by
      dsimp [k]
      rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt i.isLt, zero_add]
    have hrem : rem k = i := by
      apply Fin.ext
      change (i.val + j * L) % L = i.val
      rw [Nat.add_comm, Nat.mul_add_mod', Nat.mod_eq_of_lt i.isLt]
    refine ⟨k, ?_⟩
    change ((u ^ (k / L) : Pell.Solution₁ m) : ℤ√m) * (e (rem k)).val = z
    rw [hdiv, hrem]
    change ((u ^ j : Pell.Solution₁ m) : ℤ√m) * (e (e.symm rep')).val = z
    rw [e.apply_symm_apply]
    exact heq
  · intro k
    have hrem : rem (k + L) = rem k := by apply Fin.ext; exact Nat.add_mod_right _ _
    change ((u ^ ((k + L) / L) : Pell.Solution₁ m) : ℤ√m) * (e (rem (k + L))).val =
      (u : ℤ√m) * (((u ^ (k / L) : Pell.Solution₁ m) : ℤ√m) * (e (rem k)).val)
    rw [hrem, Nat.add_div_right _ hL, pow_succ']
    rw [← mul_assoc]
    rfl

namespace OrbitOrder

variable {m : ℤ} {hm : 2 ≤ m} (e : OrbitOrder m hm)

/-- The increasing enumeration of positive solutions, with zero-based sequence indices. -/
def term (k : ℕ) : ℤ := ((e.point k).re + 1) / m

theorem re_eq (k : ℕ) : (e.point k).re + 1 = m * e.term k := by
  unfold term
  rw [mul_comm, Int.ediv_mul_cancel (e.admissible k).1]

theorem term_isTerm (hns : ¬ IsSquare m) (k : ℕ) : IsTerm m (e.term k) := by
  obtain ⟨n, hn, hn'⟩ := point_of_index hm hns (e.admissible k) (e.height k)
  have hEq : m * e.term k = m * n := by rw [← e.re_eq, hn'.1, center]; ring
  have hi := mul_left_cancel₀ (show m ≠ 0 by omega) hEq
  rwa [hi]

theorem term_strictMono : StrictMono e.term := by
  intro i j hij
  have hi := e.re_eq i
  have hj := e.re_eq j
  have h := e.increasing hij
  by_contra! hc
  linarith only [hi, hj, h, mul_le_mul_of_nonneg_left hc (show 0 ≤ m by omega)]

theorem term_range (hns : ¬ IsSquare m) (n : ℤ) : n ∈ Set.range e.term ↔ IsTerm m n := by
  constructor
  · rintro ⟨k, rfl⟩
    exact e.term_isTerm hns k
  · intro hn
    obtain ⟨z, hz, hheight, hX⟩ := term_point hm hns hn
    obtain ⟨k, hk⟩ := e.covers z hz hheight
    have h : m * e.term k = m * n := by rw [← e.re_eq, hk, hX, center]; ring
    exact ⟨k, mul_left_cancel₀ (show m ≠ 0 by omega) h⟩

end OrbitOrder

#print axioms orbitOrder
#print axioms OrbitOrder.term_range

end Cloitre
