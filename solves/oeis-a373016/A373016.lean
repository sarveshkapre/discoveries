import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# All sharp cases of the next-square bounds for OEIS A373016

We keep the strict next-square convention even if 3n² + 2n is square.
The two equality sets are given by the same Pell transformation on
different seeds. Descent proves that the lists are exhaustive.
-/

namespace NextSquare

def base (n : ℕ) : ℕ := 3 * n ^ 2 + 2 * n

def gap (n : ℕ) : ℕ := (Nat.sqrt (base n) + 1) ^ 2 - base n

noncomputable def upper (n : ℕ) := ⌊Real.sqrt 12 * n⌋₊ + 3

theorem least (n : ℕ) :
    IsLeast {k : ℕ | 0 < k ∧ ∃ x : ℕ, base n + k = x ^ 2} (gap n) := by
  have h : base n < (Nat.sqrt (base n) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  unfold gap
  refine ⟨⟨by omega, _, Nat.add_sub_of_le h.le⟩, ?_⟩
  rintro k ⟨hk, x, hx⟩
  have hlt : Nat.sqrt (base n) < x := Nat.sqrt_lt.mpr (by rw [← sq]; omega)
  have : (Nat.sqrt (base n) + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hlt 2
  omega

private theorem floor_eq (n : ℕ) : ⌊Real.sqrt 12 * n⌋₊ = Nat.sqrt (12 * n ^ 2) := by
  rw [Nat.floor_eq_iff (by positivity)]
  have h : (Real.sqrt 12 * n) ^ 2 = 12 * (n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · have hs : (↑(Nat.sqrt (12 * n ^ 2)) : ℝ) ^ 2 ≤ (Real.sqrt 12 * n) ^ 2 := by
      rw [h]
      exact_mod_cast Nat.sqrt_le' (12 * n ^ 2)
    exact le_of_sq_le_sq hs (by positivity)
  · have hs : (Real.sqrt 12 * n) ^ 2 < (↑(Nat.sqrt (12 * n ^ 2)) + (1 : ℝ)) ^ 2 := by
      rw [h]
      exact_mod_cast Nat.lt_succ_sqrt' (12 * n ^ 2)
    exact lt_of_not_ge fun e => (not_le.mpr hs) (pow_le_pow_left₀ (by positivity) e 2)

private theorem roots {n : ℕ} (hn : 0 < n) :
    n + 1 ≤ Nat.sqrt (base n) ∧ Nat.sqrt (base n) ≤ 2 * n := by
  constructor
  · rw [Nat.le_sqrt, base]
    nlinarith
  · have h : Nat.sqrt (base n) < 2 * n + 1 := by
      rw [Nat.sqrt_lt, base]
      nlinarith
    omega

private theorem compare {n : ℕ} (hn : 0 < n) :
    2 * Nat.sqrt (base n) ≤ Nat.sqrt (12 * n ^ 2) + 2 := by
  let x := Nat.sqrt (base n)
  obtain ⟨hl, _⟩ := roots hn
  have h : x ^ 2 ≤ 3 * n ^ 2 + 2 * n := Nat.sqrt_le' (base n)
  have e : x - 1 + 1 = x := Nat.sub_add_cancel (by unfold x; omega)
  have hw : 2 * (x - 1) ≤ Nat.sqrt (12 * n ^ 2) := by
    rw [Nat.le_sqrt]
    change n + 1 ≤ x at hl
    rw [← e] at h
    nlinarith
  change 2 * x ≤ _
  omega

theorem bounds {n : ℕ} (hn : 0 < n) : 1 ≤ gap n ∧ gap n ≤ upper n := by
  have hl := (least n).1.1
  have hs := Nat.sqrt_le' (base n)
  have hi := compare hn
  unfold upper
  rw [floor_eq]
  refine ⟨hl, ?_⟩
  unfold gap
  rw [Nat.sub_le_iff_le_add]
  nlinarith

/-- Equality at the upper end is equivalent to starting on a square. -/
theorem upper_iff {n : ℕ} (hn : 0 < n) :
    gap n = upper n ↔ ∃ x : ℕ, x ^ 2 = base n := by
  have hc := compare hn
  have hr := roots hn
  have he := Nat.lt_succ_sqrt' (base n)
  unfold gap upper
  rw [floor_eq]
  constructor
  · intro e
    refine ⟨Nat.sqrt (base n), ?_⟩
    have hs := Nat.sqrt_le' (base n)
    have hp := Nat.sub_add_cancel he.le
    rw [e] at hp
    nlinarith
  · rintro ⟨x, hx⟩
    have hu : Nat.sqrt (base n) = x := by rw [← hx, sq, Nat.sqrt_eq]
    rw [hu] at hc hr ⊢
    have hlt : Nat.sqrt (12 * n ^ 2) < 2 * x - 1 := by
      rw [Nat.sqrt_lt]
      have h : 2 * x - 1 + 1 = 2 * x := by omega
      unfold base at hx
      nlinarith [congrArg (fun z : ℕ => z ^ 2) h, hr.2]
    rw [show Nat.sqrt (12 * n ^ 2) + 3 = 2 * x + 1 by omega, ← hx]
    rw [show (x + 1) ^ 2 = 2 * x + 1 + x ^ 2 by ring, Nat.add_sub_cancel]

theorem lower_iff (n : ℕ) : gap n = 1 ↔ ∃ x : ℕ, x ^ 2 = base n + 1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (least n).1.2
    exact ⟨x, by omega⟩
  · rintro ⟨x, hx⟩
    have := (least n).2 (show (1 : ℕ) ∈ {k | 0 < k ∧ ∃ y : ℕ, base n + k = y ^ 2}
      from ⟨by decide, x, hx.symm⟩)
    have := (least n).1.1
    omega

/-- Multiplication of (3n+1)+x√3 by 7+4√3 in the original coordinates. -/
def next (p : ℕ × ℕ) : ℕ × ℕ :=
  (7 * p.1 + 4 * p.2 + 2, 12 * p.1 + 7 * p.2 + 4)

/-- Offset e=0 gives upper hits, e=1 gives lower hits. -/
def orbit (e : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, e)
  | t + 1 => next (orbit e t)

private theorem preserved {n x e : ℕ} (h : x ^ 2 = base n + e) :
    (next (n, x)).2 ^ 2 = base (next (n, x)).1 + e := by
  simp only [next, base] at *
  nlinarith

private theorem orbit_eq {e : ℕ} (he : e ≤ 1) (t : ℕ) :
    (orbit e t).2 ^ 2 = base (orbit e t).1 + e := by
  induction t with
  | zero => rcases show e = 0 ∨ e = 1 by omega with rfl | rfl <;> rfl
  | succ t ih => exact preserved ih

private theorem backward {n x e : ℕ} (hn : 0 < n) (he : e ≤ 1)
    (h : x ^ 2 = base n + e) :
    ∃ a b : ℕ, a < n ∧ b ^ 2 = base a + e ∧ next (a, b) = (n, x) := by
  by_cases hsmall : n < 6
  · have hx : x < 12 := by unfold base at h; nlinarith
    have check : ∀ i : Fin 6, ∀ j : Fin 12, ∀ f : Fin 2,
        0 < i.val → j.val ^ 2 = base i.val + f.val →
        i.val = 2 ∧ j.val = 4 ∧ f.val = 0 := by decide +kernel
    obtain ⟨h₁, h₂, h₃⟩ := check ⟨n, hsmall⟩ ⟨x, hx⟩ ⟨e, by omega⟩ hn h
    simp only at h₁ h₂ h₃
    subst n x e
    exact ⟨0, 0, by decide, rfl, rfl⟩
  unfold base at h
  have hu : 4 * x ≤ 7 * n + 2 := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)]
    nlinarith
  have hv : 12 * n + 4 ≤ 7 * x := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)]
    nlinarith
  have hlt : 6 * n + 2 < 4 * x := by
    by_contra! hw
    nlinarith [Nat.pow_le_pow_left hw 2]
  let a := 7 * n + 2 - 4 * x
  let b := 7 * x - (12 * n + 4)
  have ha : a + 4 * x = 7 * n + 2 := Nat.sub_add_cancel hu
  have hb : b + (12 * n + 4) = 7 * x := Nat.sub_add_cancel hv
  have e₁ : 7 * a + 4 * b + 2 = n := by omega
  have e₂ : 12 * a + 7 * b + 4 = x := by omega
  refine ⟨a, b, by omega, ?_, Prod.ext e₁ e₂⟩
  rw [← e₁, ← e₂] at h
  unfold base
  nlinarith

private theorem classification {n e : ℕ} (he : e ≤ 1) :
    (∃ x : ℕ, x ^ 2 = base n + e) ↔ ∃ t : ℕ, (orbit e t).1 = n := by
  constructor
  · rintro ⟨x, hx⟩
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hn : n = 0
      · exact ⟨0, hn.symm⟩
      obtain ⟨a, b, ha, hb, hp⟩ := backward (by omega) he hx
      obtain ⟨t, ht⟩ := ih a ha b hb
      have hsq := orbit_eq he t
      rw [ht, ← hb] at hsq
      have ht' : (orbit e t).2 = b :=
        le_antisymm ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq.le)
          ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq.ge)
      exact ⟨t + 1, by rw [orbit, show orbit e t = (a, b) from Prod.ext ht ht', hp]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, orbit_eq he t⟩

/-- All upper hits, starting with 2, 32, 450, 6272. -/
theorem upper_indices {n : ℕ} (hn : 0 < n) :
    gap n = upper n ↔ ∃ t : ℕ, (orbit 0 (t + 1)).1 = n := by
  rw [upper_iff hn, ← show base n + 0 = base n from rfl, classification (by decide)]
  constructor
  · rintro ⟨_ | t, h⟩
    · exact absurd h.symm hn.ne'
    · exact ⟨t, h⟩
  · rintro ⟨t, h⟩
    exact ⟨t + 1, h⟩

/-- All lower hits, starting with 6, 88, 1230, 17136. -/
theorem lower_indices {n : ℕ} (hn : 0 < n) :
    gap n = 1 ↔ ∃ t : ℕ, (orbit 1 (t + 1)).1 = n := by
  rw [lower_iff, classification (by decide)]
  constructor
  · rintro ⟨_ | t, h⟩
    · exact absurd h.symm hn.ne'
    · exact ⟨t, h⟩
  · rintro ⟨t, h⟩
    exact ⟨t + 1, h⟩

private theorem ordered {p q : ℕ × ℕ} (h : p.1 ≤ q.1) (h' : p.2 < q.2) :
    (next p).1 < (next q).1 ∧ (next p).2 < (next q).2 := by
  simp only [next]
  omega

theorem interlace (t : ℕ) :
    (orbit 0 (t + 1)).1 < (orbit 1 (t + 1)).1 ∧
    (orbit 1 (t + 1)).1 < (orbit 0 (t + 2)).1 := by
  have between (i : ℕ) :
      ((orbit 0 i).1 ≤ (orbit 1 i).1 ∧ (orbit 0 i).2 < (orbit 1 i).2) ∧
      ((orbit 1 i).1 ≤ (orbit 0 (i + 1)).1 ∧ (orbit 1 i).2 < (orbit 0 (i + 1)).2) := by
    induction i with
    | zero => decide
    | succ i ih =>
      have u := ordered ih.1.1 ih.1.2
      have v := ordered ih.2.1 ih.2.2
      exact ⟨⟨u.1.le, u.2⟩, v.1.le, v.2⟩
  obtain ⟨h, g⟩ := between t
  exact ⟨(ordered h.1 h.2).1, (ordered g.1 g.2).1⟩

/-- Both equalities occur beyond every cutoff. -/
theorem sharp (N : ℕ) : ∃ u v : ℕ, N < u ∧ u < v ∧ gap u = upper u ∧ gap v = 1 := by
  have grows (t : ℕ) : t ≤ (orbit 0 t).1 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [orbit, next]
      simp only
      omega
  have h := grows (N + 1)
  have g := (interlace N).1
  exact ⟨_, _, h, g, (upper_indices (by omega)).mpr ⟨N, rfl⟩,
    (lower_indices (by omega)).mpr ⟨N, rfl⟩⟩

end NextSquare
