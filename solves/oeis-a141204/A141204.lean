import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ComputeDegree

/-! # The coupled complementary sequences of OEIS A141204–A141207

The two gaps are controlled simultaneously. We measure errors relative
to each slope, so taking a positive linear combination costs nothing.
-/

open Filter Finset
open scoped Topology

namespace Hanna

/-- Hanna's equations, including the choice of branch for each cubic. -/
structure Slopes (q r : ℝ) : Prop where
  qpos : 0 < q
  rpos : 0 < r
  qlt : q < 1
  rlt : r < 1
  qirr : Irrational q
  rirr : Irrational r
  qroot : IsLeast {t : ℝ | 0 < t ∧ 1 - 4*t + 2*t^2 + 2*t^3 = 0} q
  rroot : IsLeast {t : ℝ | 0 < t ∧ 2 - 4*t + t^3 = 0} r
  first : q * (2 * (1 + q) + (1 + r)) = 1 + q
  second : r * ((1 + q) + (1 + r)) = 1 + r

open Polynomial in
private lemma irrational_root {r : ℝ} (hr : 0 < r) (hlt : r < 1)
    (he : 2 - 4*r + r^3 = 0) : Irrational r := by
  rintro ⟨z, rfl⟩
  let p : ℤ[X] := X^3 + (C (-4) * X + C 2)
  have hm : p.Monic := by
    apply monic_X_pow_add
    compute_degree!
  have hz : 2 - 4*z + z^3 = 0 := by exact_mod_cast he
  have hp : aeval z p = 0 := by
    simp only [p, map_add, map_pow, aeval_X, map_mul, aeval_C]
    norm_num
    linarith
  obtain ⟨a, ha, _⟩ := exists_integer_of_is_root_of_monic hm hp
  have hz' : z = (a : ℚ) := by simpa using ha
  rw [hz'] at hr hlt
  have ha₀ : 0 < a := by exact_mod_cast hr
  have ha₁ : a < 1 := by exact_mod_cast hlt
  omega

theorem slopes_exist : ∃ q r : ℝ, Slopes q r := by
  let f (x : ℝ) := 2 - 4*x + x^3
  have h : Continuous f := by unfold f; fun_prop
  obtain ⟨r, ⟨hr, hr'⟩, he⟩ := intermediate_value_Icc'
    (show (53 : ℝ)/100 ≤ 54/100 by norm_num) h.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (54/100)) (f (53/100)) by norm_num [f])
  change 2 - 4*r + r^3 = 0 at he
  let q := 1 - r - r^2 / 2
  have hq : 0 < q := by unfold q; nlinarith
  have hq' : q < 2/5 := by unfold q; nlinarith
  have eq : 1 - 4*q + 2*q^2 + 2*q^3 = 0 := by
    unfold q
    linear_combination (1/2 - 2*r - 3*r^2/2 - r^3/4) * he
  have first : q * (2 * (1 + q) + (1 + r)) = 1 + q := by
    unfold q
    linear_combination (r+3)/2 * he
  have irr := irrational_root (by linarith : 0 < r) (by linarith) he
  refine ⟨q, r, hq, by linarith, by linarith, by linarith, ?_, irr,
    ⟨⟨hq, eq⟩, ?_⟩, ⟨⟨by linarith, he⟩, ?_⟩, first, ?_⟩
  · rintro ⟨z, hz⟩
    apply irr
    refine ⟨1/z - 2 - 2*z, ?_⟩
    push_cast
    rw [hz]
    field_simp
    linarith
  · rintro t ⟨ht, et⟩
    by_contra! lt
    have neg : -4 + 2*(q+t) + 2*(q^2+q*t+t^2) < 0 := by
      nlinarith [mul_lt_mul_of_pos_left lt hq]
    have bad := mul_neg_of_pos_of_neg (sub_pos.mpr lt) neg
    linarith
  · rintro t ⟨ht, et⟩
    by_contra! lt
    have neg : -4 + (r^2+r*t+t^2) < 0 := by
      nlinarith [mul_lt_mul_of_pos_left lt (by linarith : 0 < r)]
    have bad := mul_neg_of_pos_of_neg (sub_pos.mpr lt) neg
    linarith
  · unfold q
    linear_combination -he/2

/-- The zeroes serve only as left endpoints for empty gaps. -/
structure Pair (x z : ℕ → ℕ) : Prop where
  xzero : x 0 = 0
  zzero : z 0 = 0
  sx : StrictMono x
  sz : StrictMono z
  apart : ∀ i j, 0 < i → 0 < j → x i ≠ z j
  cover : ∀ m, 0 < m → (∃ i, x i = m) ∨ ∃ j, z j = m

variable {x y z : ℕ → ℕ}

theorem Pair.gap (p : Pair x z) {n : ℕ} (hn : 0 < n) :
    ∃ k, x n = n + k ∧ z k < x n ∧ x n < z (k+1) := by
  have ex : ∃ k, x n < z (k+1) := ⟨x n, p.sz.id_le _⟩
  let k := Nat.find ex
  have hi : x n < z (k+1) := Nat.find_spec ex
  have lo : z k < x n := by
    by_cases hk : k = 0
    · rw [hk, p.zzero, ← p.xzero]
      exact p.sx hn
    have h := Nat.find_min ex (show k-1 < k by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact lt_of_le_of_ne (not_lt.mp h) (p.apart n k hn (by omega)).symm
  refine ⟨k, ?_, lo, hi⟩
  have eq : Ioc 0 (x n) = (Ioc 0 n).image x ∪ (Ioc 0 k).image z := by
    ext m
    simp only [mem_Ioc, mem_union, mem_image]
    constructor
    · rintro ⟨hm, hl⟩
      rcases p.cover m hm with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [← p.xzero] at hm
        exact .inl ⟨i, ⟨p.sx.lt_iff_lt.mp hm, p.sx.le_iff_le.mp hl⟩, rfl⟩
      · rw [← p.zzero] at hm
        exact .inr ⟨i, ⟨p.sz.lt_iff_lt.mp hm,
          Nat.le_of_lt_succ (p.sz.lt_iff_lt.mp (hl.trans_lt hi))⟩, rfl⟩
    · rintro (⟨i, ⟨a,b⟩, rfl⟩ | ⟨i, ⟨a,b⟩, rfl⟩)
      · exact ⟨p.xzero ▸ p.sx a, p.sx.monotone b⟩
      · exact ⟨p.zzero ▸ p.sz a, (p.sz.monotone b).trans lo.le⟩
  have dis : Disjoint ((Ioc 0 n).image x) ((Ioc 0 k).image z) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨i, hi', rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, hji⟩ := mem_image.mp hb
    exact p.apart i j (mem_Ioc.mp hi').1 (mem_Ioc.mp hj).1 hji.symm
  have c := congrArg card eq
  rw [card_union_of_disjoint dis, card_image_of_injective _ p.sx.injective,
    card_image_of_injective _ p.sz.injective] at c
  simpa using c

private lemma Pair.upper (p : Pair x z) (b : ∀ k, 2*k ≤ z k) (n : ℕ) :
    x n ≤ 2*n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [p.xzero]
  obtain ⟨k, h, h', _⟩ := p.gap hn
  have := b k
  omega

abbrev u (x y : ℕ → ℕ) (n : ℕ) := 2*x n + y n
abbrev v (x y : ℕ → ℕ) (n : ℕ) := x n + y n

/-! ## The least-choice construction -/

section Construction

private lemma available {n : ℕ} (a : ℕ) (f : Fin (n+1) → ℕ) :
    ∃ m, a < m ∧ ∀ i, f i ≠ m := by
  refine ⟨a + univ.sup f + 1, by omega, fun i => ?_⟩
  have h : f i ≤ univ.sup f := le_sup (mem_univ i)
  omega

private noncomputable def fresh {n : ℕ} (a : ℕ) (f : Fin (n+1) → ℕ) :=
  Nat.find (available a f)

/-- Choose both new terms using the already used values in their respective
complements. The excluded zero has no effect on the minimum. -/
noncomputable def greedy : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => (fresh (greedy n).1 (fun i : Fin (n+1) => 2*(greedy i.val).1 + (greedy i.val).2),
      fresh (greedy n).2 (fun i : Fin (n+1) => (greedy i.val).1 + (greedy i.val).2))
termination_by n => n
decreasing_by all_goals omega

private def Rule (x z : ℕ → ℕ) : Prop :=
  ∀ n, x (n+1) = fresh (x n) (fun i : Fin (n+1) => z i.val)

private theorem Rule.mono {x z : ℕ → ℕ} (e : Rule x z) : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [e n]
  exact (Nat.find_spec (available _ _)).1

private theorem Rule.pair {x z : ℕ → ℕ} (e : Rule x z)
    (h : x 0 = 0) (h' : z 0 = 0) (sz : StrictMono z) (gt : ∀ i, 0 < i → x i < z i) :
    Pair x z := by
  refine ⟨h, h', e.mono, sz, ?_, ?_⟩
  · rintro (_ | i) j hi hj
    · omega
    rcases le_or_gt j i with le | lt
    · rw [e i]
      exact ((Nat.find_spec (available (x i) (fun k : Fin (i+1) => z k.val))).2
        ⟨j, Nat.lt_succ_of_le le⟩).symm
    exact ((e.mono.monotone lt).trans_lt (gt j hj)).ne
  · intro m hm
    by_cases c : ∃ j, z j = m
    · exact Or.inr c
    left
    have ex : ∃ i, m ≤ x i := ⟨m, e.mono.id_le m⟩
    have hn := Nat.find_spec ex
    have mi := @Nat.find_min _ _ ex
    generalize Nat.find ex = k at hn mi
    cases k with
    | zero => omega
    | succ k =>
      refine ⟨k+1, le_antisymm ?_ hn⟩
      rw [e k]
      exact Nat.find_min' (available _ _) ⟨lt_of_not_ge (mi (Nat.lt_succ_self k)),
        fun j eq => c ⟨j.val, eq⟩⟩

/-- The sequences specified by the two simultaneous least choices do
satisfy both partition conditions. -/
theorem greedy_pairs :
    let x := fun n => (greedy n).1
    let y := fun n => (greedy n).2
    Pair x (u x y) ∧ Pair y (v x y) := by
  intro x y
  have hx : Rule x (u x y) := by intro n; unfold x y u; rw [greedy]
  have hy : Rule y (v x y) := by intro n; unfold x y v; rw [greedy]
  have a : x 0 = 0 := by simp [x, greedy]
  have b : y 0 = 0 := by simp [y, greedy]
  constructor
  · apply hx.pair a (by simp [u, a, b])
    · intro i j h
      unfold u
      have h₁ := hx.mono h
      have h₂ := hy.mono h
      omega
    · intro i hi
      unfold u
      have := hx.mono hi
      omega
  · apply hy.pair b (by simp [v, a, b])
    · exact hx.mono.add hy.mono
    · intro i hi
      unfold v
      have := hx.mono hi
      omega

end Construction

variable (p : Pair x (u x y)) (s : Pair y (v x y))
include p s

private theorem coarse (n : ℕ) :
    x n ≤ 2*n ∧ y n ≤ 2*n ∧ 4*n ≤ 3*y n + 3 := by
  have a := p.upper fun k =>
    (Nat.mul_le_mul_left 2 (p.sx.id_le k)).trans (Nat.le_add_right _ _)
  have b := s.upper (fun k => by
    rw [two_mul]
    exact Nat.add_le_add (p.sx.id_le k) (s.sx.id_le k))
  refine ⟨a n, b n, ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · omega
  obtain ⟨k, h, _, hi⟩ := s.gap hn
  unfold v at hi
  have ha := a (k+1)
  have hb := b (k+1)
  omega

/-- One unit of this allowance pays for an inverse gap. -/
noncomputable def budget (n : ℕ) : ℝ := 32 + Real.log n / Real.log (5/4)

omit p s in
private lemma step {n j : ℕ} (hn : 32 ≤ n) (hj : 5*j ≤ 4*n) :
    budget j + 1 ≤ budget n := by
  have den : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  have m : Real.log j + Real.log (5/4) ≤ Real.log n := by
    have b : (32 : ℝ) ≤ n := by exact_mod_cast hn
    rcases j.eq_zero_or_pos with rfl | h
    · simp only [Nat.cast_zero, Real.log_zero, zero_add]
      exact Real.log_le_log (by norm_num) (by linarith)
    have t : 5*(j : ℝ) ≤ 4*n := by exact_mod_cast hj
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  unfold budget
  rw [add_assoc, add_le_add_iff_left, div_add_one den.ne', div_le_div_iff_of_pos_right den]
  exact m

omit p s in
private lemma small {n w : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hn : n < 32)
    (lo : n ≤ w) (hi : w ≤ 2*n) :
    |(w : ℝ) - (1+q)*n| ≤ (1+q)*budget n := by
  have b : (32 : ℝ) ≤ budget n := by
    have g : 0 ≤ Real.log n := by
      rcases n.eq_zero_or_pos with rfl | h
      · simp
      exact Real.log_nonneg (by exact_mod_cast h)
    exact le_add_of_nonneg_right (div_nonneg g (Real.log_pos (by norm_num : (1 : ℝ) < 5/4)).le)
  have bn : (n : ℝ) ≤ budget n := le_trans (by exact_mod_cast hn.le) b
  have a : (n : ℝ) ≤ w := by exact_mod_cast lo
  have c : (w : ℝ) ≤ 2*n := by exact_mod_cast hi
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]

omit p s in
private lemma invert {q m : ℝ} (hq : 0 < q) (hm : q*m = 1+q)
    {n k : ℕ} (eq : x n = n + k) (lo : z k < x n) (hi : x n < z (k+1))
    (h : ∀ j ∈ ({k,k+1} : Finset ℕ),
      m * (j - (budget n - 1)) ≤ (z j : ℝ) ∧
        (z j : ℝ) ≤ m * (j + (budget n - 1))) :
    |(x n : ℝ) - (1+q)*n| ≤ (1+q)*budget n := by
  have e : (x n : ℝ) = n + (k : ℝ) := by exact_mod_cast eq
  have a := (h k (by simp)).1.trans (show (z k : ℝ) ≤ x n by exact_mod_cast lo.le)
  have b := (show (x n : ℝ) ≤ z (k+1) by exact_mod_cast hi.le).trans (h (k+1) (by simp)).2
  replace a := mul_le_mul_of_nonneg_left a hq.le
  replace b := mul_le_mul_of_nonneg_left b hq.le
  rw [← mul_assoc, hm, e] at a b
  push_cast at b
  rw [abs_le, e]
  constructor <;> linarith

/-- Simultaneous logarithmic error bounds for the two base sequences. -/
theorem discrepancy {q r : ℝ} (a : Slopes q r) (n : ℕ) :
    |(x n : ℝ) - (1+q)*n| ≤ (1+q)*budget n ∧
    |(y n : ℝ) - (1+r)*n| ≤ (1+r)*budget n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 32 with hn | hn
    · obtain ⟨hx, hy, _⟩ := coarse p s n
      exact ⟨small a.qpos a.qlt hn (p.sx.id_le n) hx,
        small a.rpos a.rlt hn (s.sx.id_le n) hy⟩
    have prev (j : ℕ) (hj : 5*j ≤ 4*n) :
        (1+q) * (j - (budget n - 1)) ≤ (x j : ℝ) ∧
        (x j : ℝ) ≤ (1+q) * (j + (budget n - 1)) ∧
        (1+r) * (j - (budget n - 1)) ≤ (y j : ℝ) ∧
        (y j : ℝ) ≤ (1+r) * (j + (budget n - 1)) := by
      obtain ⟨hx,hy⟩ := ih j (by omega)
      have b := step hn hj
      have hx' := abs_le.mp (hx.trans (mul_le_mul_of_nonneg_left
        (show budget j ≤ budget n - 1 by linarith) (by linarith [a.qpos])))
      have hy' := abs_le.mp (hy.trans (mul_le_mul_of_nonneg_left
        (show budget j ≤ budget n - 1 by linarith) (by linarith [a.rpos])))
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    constructor
    · obtain ⟨k, eq, lo, hi⟩ := p.gap (show 0 < n by omega)
      refine invert a.qpos a.first eq lo hi ?_
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      have xk : k ≤ x k := p.sx.id_le k
      have yk : k ≤ y k := s.sx.id_le k
      unfold u at lo ⊢
      obtain ⟨xl,xh,yl,yh⟩ := prev j (by omega)
      push_cast
      constructor <;> linarith
    · obtain ⟨k, eq, lo, hi⟩ := s.gap (show 0 < n by omega)
      refine invert a.rpos a.second eq lo hi ?_
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      have xk : k ≤ x k := p.sx.id_le k
      have yk := (coarse p s k).2.2
      unfold v at lo ⊢
      obtain ⟨xl,xh,yl,yh⟩ := prev j (by omega)
      push_cast
      constructor <;> linarith

omit p s in
private lemma normalized (a : ℝ) (err : ∀ n, |(x n : ℝ) - a*n| ≤ a*budget n) :
    Tendsto (fun n : ℕ => (x n : ℝ) / n) atTop (𝓝 a) := by
  have l : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have b : Tendsto (fun n : ℕ => a * budget n / n) atTop (𝓝 0) := by
    have t := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 32).add
      (l.div_const (Real.log (5/4)))
    convert t.const_mul a using 1
    · ext n
      unfold budget
      ring
    · simp
  have lo := (tendsto_const_nhds (x := a)).sub b
  have hi := (tendsto_const_nhds (x := a)).add b
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    linarith [(abs_le.mp (err n)).1]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by positivity)]
    linarith [(abs_le.mp (err n)).2]

/-- All six limits, with both irrational parameters fixed by their cubics. -/
theorem full :
    ∃ q r : ℝ, Slopes q r ∧
      Tendsto (fun n : ℕ => (x n : ℝ) / n) atTop (𝓝 (1+q)) ∧
      Tendsto (fun n : ℕ => (u x y n : ℝ) / n) atTop (𝓝 (1+1/q)) ∧
      Tendsto (fun n : ℕ => (y n : ℝ) / n) atTop (𝓝 (1+r)) ∧
      Tendsto (fun n : ℕ => (v x y n : ℝ) / n) atTop (𝓝 (1+1/r)) ∧
      Tendsto (fun n : ℕ => (x n : ℝ) / u x y n) atTop (𝓝 q) ∧
      Tendsto (fun n : ℕ => (y n : ℝ) / v x y n) atTop (𝓝 r) := by
  obtain ⟨q,r,a⟩ := slopes_exist
  have hx := normalized (1+q) (x := x) (fun n => (discrepancy p s a n).1)
  have hy := normalized (1+r) (x := y) (fun n => (discrepancy p s a n).2)
  have hu : Tendsto (fun n : ℕ => (u x y n : ℝ) / n) atTop
      (𝓝 (2 * (1+q) + (1+r))) := by
    simpa [u, add_div, mul_div_assoc] using (hx.const_mul 2).add hy
  have hv : Tendsto (fun n : ℕ => (v x y n : ℝ) / n) atTop
      (𝓝 ((1+q) + (1+r))) := by
    simpa [v, add_div] using hx.add hy
  have hq := a.qpos
  have hr := a.rpos
  refine ⟨q,r,a,hx,?_,hy,?_,?_,?_⟩
  · convert hu using 2
    field_simp
    linarith [a.first]
  · convert hv using 2
    field_simp
    linarith [a.second]
  · have t := hx.div hu (by positivity)
    rw [(div_eq_iff (by positivity)).mpr a.first.symm] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (by positivity : (n : ℝ) ≠ 0) _ _
  · have t := hy.div hv (by positivity)
    rw [(div_eq_iff (by positivity)).mpr a.second.symm] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ (by positivity : (n : ℝ) ≠ 0) _ _

end Hanna
