import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A four - divisibility criterion for perturbed eighth - turns

The map acts on integer coordinates. The displacement, symmetries and
one local rule are hypotheses. The accompanying proof checks them for
the first symmetrized strip matching in OEIS A368124.
-/

open Function

namespace StripCycles

abbrev Point := ℤ × ℤ

/-- Clockwise quarter - turn. -/
def B (p : Point) : Point := (p.2, -p.1)
def J (p : Point) : Point := (p.1, -p.2)
def V (p : Point) : Point := (-p.1, p.2)
def S (p : Point) : Point := (p.2, p.1)
def A (p : Point) : Point := (-p.2, -p.1)

noncomputable def c : ℝ := Real.sqrt 2 / 2

noncomputable def err (p q : Point) : ℝ :=
  ((q.1 : ℝ) - c * (p.1 - (p.2 : ℝ)))^2 +
    ((q.2 : ℝ) - c * (p.1 + (p.2 : ℝ)))^2

def Near (p q : Point) : Prop := err p q < 1

/-- In the moving frame, advance twice and undo a quarter - turn. -/
def drift (F : Point → Point) := B ∘ F^[2]

structure Rules (F : Point → Point) : Prop where
  near : ∀ p, Near p (F p)
  turn : Function.Commute F B
  reverse : ∀ p, F (J (F p)) = J p
  seam : ∀ p, F p = V p → drift F p = p

variable {F : Point → Point} {p q : Point} {n : ℕ}

private lemma c_sq : 2 * c^2 = 1 := by
  unfold c
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma lattice {x y u v : ℤ}
    (h : ((x : ℝ) - u)^2 + ((y : ℝ) - v)^2 < 1) : (x, y) = (u, v) := by
  have z : (x - u)^2 + (y - v)^2 < 1 := by exact_mod_cast h
  have a : x = u := by nlinarith [sq_nonneg (y - v)]
  have b : y = v := by nlinarith [sq_nonneg (x - u)]
  rw [a, b]

private lemma zero (h : Rules F) : F (0, 0) = (0, 0) := by
  have e := h.near (0, 0)
  apply lattice
  simpa [Near, err] using e

private lemma nonzero (h : Rules F) (hp : p ≠ (0, 0)) : F p ≠ (0, 0) := by
  intro eq
  have e := h.reverse p
  rw [eq, show J (0, 0) = (0, 0) by simp [J], zero h] at e
  apply hp
  exact Prod.ext (by simpa [J, eq_comm] using congrArg Prod.fst e)
    (by simpa [J, eq_comm] using congrArg Prod.snd e)

private lemma half (h : Rules F) (period : F^[n] p = p) (bad : ¬4 ∣ n) :
    ∃ k, (drift F)^[k] p = (-p.1, -p.2) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, n * t % 4 = 2 := by
    by_cases h2 : n%4 = 2
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
  have step : (F^[2])^[n * t] p = p := by
    rw [← iterate_mul, show 2 * (n * t) = n * (2 * t) by ring, iterate_mul]
    exact iterate_fixed period _
  have turn : B^[4] p = p := by simp [B, iterate_succ_apply]
  refine ⟨n * t, ?_⟩
  have comm : Function.Commute B F^[2] := (h.turn.iterate_left 2).symm
  rw [drift, comm.comp_iterate (n * t), comp_apply, step]
  rw [show n * t = 2 + 4 * (n * t / 4) by omega, iterate_add_apply,
    iterate_mul, iterate_fixed turn]
  simp [B, iterate_succ_apply]

private lemma short_step (h : Rules F) (p : Point) :
    -1 ≤ (drift F p).2 - p.2 ∧ (drift F p).2 - p.2 ≤ 1 := by
  let a := ((F p).1 : ℝ) - c * (p.1 - (p.2 : ℝ))
  let b := ((F p).2 : ℝ) - c * (p.1 + (p.2 : ℝ))
  let d := ((F (F p)).1 : ℝ) - c * ((F p).1 - ((F p).2 : ℝ))
  have e : a^2 + b^2 < 1 := h.near p
  have sq : (c * (a - b))^2 < 1 := by
    rw [mul_pow]
    nlinarith [congrArg (fun t => t * (a - b)^2) c_sq, sq_nonneg (a + b)]
  have hd : d^2 < 1 := by
    have e' := h.near (F p)
    unfold Near err at e'
    unfold d
    linarith [sq_nonneg (((F (F p)).2 : ℝ) - c * ((F p).1 + ((F p).2 : ℝ)))]
  have eq : d + c * (a - b) = ((F (F p)).1 : ℝ) + p.2 := by
    unfold d a b
    linear_combination (p.2 : ℝ) * c_sq
  have small : -2 < ((F (F p)).1 : ℝ) + p.2 ∧ ((F (F p)).1 : ℝ) + p.2 < 2 := by
    constructor <;> nlinarith [sq_nonneg (d + 1), sq_nonneg (d - 1),
      sq_nonneg (c * (a - b) + 1), sq_nonneg (c * (a - b) - 1)]
  have z : -2 < (F (F p)).1 + p.2 ∧ (F (F p)).1 + p.2 < 2 := by exact_mod_cast small
  change -1 ≤ -(F (F p)).1 - p.2 ∧ -(F (F p)).1 - p.2 ≤ 1
  omega

private def Bad (F : Point → Point) (n : ℕ) (p : Point) : Prop :=
  p ≠ (0, 0) ∧ F^[n] p = p ∧ ¬4 ∣ n

private lemma move (h : Rules F) (hp : Bad F n p) : Bad F n (drift F p) := by
  have comm : Function.Commute F (drift F) :=
    h.turn.comp_right (Function.Commute.iterate_self F 2).symm
  refine ⟨?_, by rw [comm.iterate_left n p, hp.2.1], hp.2.2⟩
  have nz := nonzero h (nonzero h hp.1)
  change B (F (F p)) ≠ (0, 0)
  simpa [B, Prod.ext_iff, and_comm] using nz

/-- An orbit of a forbidden period has a horizontal representative. -/
private lemma axis (h : Rules F) (hp : Bad F n p) :
    ∃ q, Bad F n q ∧ q.2 = 0 := by
  obtain ⟨k, hk⟩ := half h hp.2.1 hp.2.2
  by_contra! no
  have step (i : ℕ) : Bad F n ((drift F)^[i] p) ∧
      (0 < ((drift F)^[i] p).2 ↔ 0 < p.2) := by
    induction i with
    | zero => exact ⟨hp, Iff.rfl⟩
    | succ i ih =>
      rw [iterate_succ_apply']
      refine ⟨move h ih.1, ?_⟩
      have e := short_step h ((drift F)^[i] p)
      have a := no _ ih.1
      have b := no _ (move h ih.1)
      exact Iff.trans (by omega) ih.2
  have e := (step k).2
  rw [hk] at e
  have := no p hp
  omega

/-- A diagonal encounter at any later time, pulled back to the start. -/
private def Return (F : Point → Point) (p : Point) : Prop :=
  ∃ m, F^[m] p = S p ∨ F^[m] p = A p

private lemma diag (h : Rules F) (p : Point) : F (S (F p)) = S p := by
  have e (q : Point) : S q = B (B (B (J q))) := by simp [S, B, J]
  rw [e, h.turn, h.turn, h.turn, h.reverse, ← e]

private lemma anti (h : Rules F) (p : Point) : F (A (F p)) = A p := by
  have e (q : Point) : A q = B (J q) := by rfl
  rw [e, h.turn, h.reverse, ← e]

private lemma pull (h : Rules F) (e : Return F (F p)) : Return F p := by
  obtain ⟨m, hm⟩ := e
  refine ⟨(m + 1) + 1, ?_⟩
  rw [iterate_succ_apply', iterate_succ_apply]
  rcases hm with a|a
  · exact .inl (by rw [a, diag h])
  · exact .inr (by rw [a, anti h])

private lemma pull_drift (h : Rules F) (e : Return F (drift F p)) : Return F p := by
  apply pull h
  apply pull h
  obtain ⟨m, hm⟩ := e
  refine ⟨m, ?_⟩
  change F^[m] (B (F (F p))) = _ ∨ F^[m] (B (F (F p))) = _ at hm
  rw [h.turn.iterate_left m] at hm
  change B _ = S (B (F (F p))) ∨ B _ = A (B (F (F p))) at hm
  simp only [Prod.ext_iff, B, S, A] at hm ⊢
  omega

private lemma incompatible (h : Rules F) (hp : Bad F n p) (hy : p.2 = 0) :
    ¬ Return F p := by
  rintro ⟨m, hm⟩
  have e : ∃ t, F^[t] p = B p := by
    rcases hm with s|a
    · have b : F^[m] p = B (B (B p)) := by rw [s]; simp [B, S, hy]
      have r := h.turn.iterate_left m
      refine ⟨m * 3, ?_⟩
      have commute (x : Point) : F^[m] (B x) = B (F^[m] x) := r x
      rw [iterate_mul]
      change F^[m] (F^[m] (F^[m] p)) = B p
      simp only [b, commute]
      simp [B]
    · exact ⟨m, by rw [a]; simp [A, B, hy]⟩
  obtain ⟨t, ht⟩ := e
  have move_by (i : ℕ) : (F^[t])^[i] p = B^[i] p := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply, ht, (h.turn.iterate_left t).iterate_left i, ih,
        iterate_succ_apply']
  have fixed := (move_by n).symm
  rw [← iterate_mul, Nat.mul_comm, iterate_mul, iterate_fixed hp.2.1] at fixed
  have turn : B^[4] p = p := by simp [B, iterate_succ_apply]
  have hmod := hp.2.2
  rw [show n = n%4 + 4 * (n / 4) by omega, iterate_add_apply, iterate_mul,
    iterate_fixed turn] at fixed
  have : n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  apply hp.1
  rcases this with eq | eq | eq <;> rw [eq] at fixed <;>
    simp [iterate_succ_apply, B, Prod.ext_iff] at fixed ⊢ <;> omega

/-! ## Crossing the ray at 22.5 degrees

The signs of a and b are measured before and after an eighth - turn.
If the signs disagree, reflection brings an integer point still closer.
Two distinct integer points cannot be at distance less than one.
-/

private noncomputable def a (p : Point) : ℝ := (1 + c) * p.2 - c * p.1
private noncomputable def b (p : Point) : ℝ := c * p.2 - (1 + c) * p.1

private lemma positive : 0 < 1 + c := by unfold c; positivity

private noncomputable def sqDist (p q : Point) : ℝ :=
  ((p.1 : ℝ) - q.1)^2 + ((p.2 : ℝ) - q.2)^2

private lemma closer {r : Point} {s : ℝ} (near : Near p q) (cross : s ≤ 0)
    (e : (1 + c) * (err p q - sqDist q r) + 2 * s = 0) : q = r := by
  have z : 0 ≤ (1 + c) * (err p q - sqDist q r) := by linarith
  have bound : err p q < 1 := near
  have small : sqDist q r < 1 := by linarith [nonneg_of_mul_nonneg_right z positive]
  exact lattice small

private lemma first (near : Near p q) (cross : a p * b q ≤ 0) : q = S p := by
  apply closer near cross
  simp only [a, b, S, err, sqDist]
  linear_combination ((1 + c) * ((p.1 : ℝ)^2 + (p.2 : ℝ)^2) - 2 * (p.1 : ℝ) * q.2) * c_sq

private lemma second (near : Near p q) (cross : b p * a (B q) ≤ 0) : q = V p := by
  apply closer near cross
  simp only [a, b, B, V, err, sqDist, Int.cast_neg]
  linear_combination ((1 + c) * ((p.1 : ℝ)^2 + (p.2 : ℝ)^2) - 2 * (p.2 : ℝ) * q.2) * c_sq

private lemma keep (h : Rules F) (hp : Bad F n p) (nr : ¬ Return F p) :
    (0 < a p ↔ 0 < a (drift F p)) ∧ a p ≠ 0 := by
  have u : 0 < a p * b (F p) := by
    by_contra! le
    exact nr ⟨1, .inl (first (h.near p) le)⟩
  have v : 0 < b (F p) * a (drift F p) := by
    by_contra! le
    have fixed := h.seam (F p) (second (h.near (F p)) le)
    have comm : Function.Commute F (drift F) :=
      h.turn.comp_right (Function.Commute.iterate_self F 2).symm
    have inj : Injective F := by
      intro x y e
      have a := h.reverse x
      rw [e, h.reverse] at a
      simpa [J, Prod.ext_iff, eq_comm] using a
    have f : drift F p = p := inj ((comm p).trans fixed)
    obtain ⟨k, hk⟩ := half h hp.2.1 hp.2.2
    rw [iterate_fixed f] at hk
    apply hp.1
    simp only [Prod.ext_iff] at hk ⊢
    omega
  rcases mul_pos_iff.mp u with e|e <;> rcases mul_pos_iff.mp v with d|d <;>
    grind

/-- Every positive period of every nonzero point is a multiple of four. -/
theorem four_dvd_period (h : Rules F) (nz : p ≠ (0, 0)) (period : F^[n] p = p) : 4 ∣ n := by
  by_contra bad
  obtain ⟨q, hq, hy⟩ := axis h (show Bad F n p from ⟨nz, period, bad⟩)
  have nr := incompatible h hq hy
  have invariant (k : ℕ) : Bad F n ((drift F)^[k] q) ∧ ¬ Return F ((drift F)^[k] q) ∧
      (0 < a q ↔ 0 < a ((drift F)^[k] q)) := by
    induction k with
    | zero => exact ⟨hq, nr, Iff.rfl⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      exact ⟨move h ih.1, fun e => ih.2.1 (pull_drift h e),
        ih.2.2.trans (keep h ih.1 ih.2.1).1⟩
  obtain ⟨k, hk⟩ := half h hq.2.1 hq.2.2
  have e := (invariant k).2.2
  rw [hk, show a (-q.1, -q.2) = -a q by simp [a]; ring] at e
  rcases (keep h hq nr).2.lt_or_gt with lt|gt
  · exact (not_lt_of_gt lt) (e.mpr (by linarith))
  · linarith [e.mp gt]

end StripCycles
