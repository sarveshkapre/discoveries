module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The first correction to the growth of Quet's sequence (A094589)

The increment at n is the largest earlier value at most n. On each
constant-increment interval, the doubled quadratic deficit increases by
the square of the distance from its left endpoint.
-/

namespace Quet

open Finset Filter Topology Real

noncomputable section

def next : (m : ℕ) → (∀ i, i < m → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, prev =>
    if n = 0 then 1 else
      prev n (by omega) + univ.sup (fun i : Fin (n + 1) =>
        if prev i i.isLt ≤ n then prev i i.isLt else 0)

/-- Indexing starts at one. The extra term a(0)=0 is a sentinel. -/
def a (n : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) n next

def inc (n : ℕ) : ℕ :=
  univ.sup (fun i : Fin (n + 1) => if a i ≤ n then a i else 0)

@[simp] theorem zero : a 0 = 0 := by rw [a, Nat.strongRecOn_eq]; rfl
@[simp] theorem one : a 1 = 1 := by rw [a, Nat.strongRecOn_eq]; rfl

theorem step {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = a n + inc n := by
  unfold a
  rw [Nat.strongRecOn_eq]
  simp only [next, ite_eq_right (by omega : n ≠ 0)]
  rfl

private lemma inc_le (n : ℕ) : inc n ≤ n := by
  apply Finset.sup_le
  intro i _
  split <;> omega

private lemma le_inc {n i : ℕ} (hi : i ≤ n) (ha : a i ≤ n) : a i ≤ inc n := by
  unfold inc
  have h : (if a i ≤ n then a i else 0) ≤ _ :=
    Finset.le_sup (f := fun j : Fin (n + 1) => if a j ≤ n then a j else 0)
      (mem_univ (⟨i, by omega⟩ : Fin (n + 1)))
  simpa only [ite_eq_left ha] using h

theorem increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have h := le_inc (i := 1) (n := n) (by omega) (by rw [one]; omega)
  rw [step (by omega : 1 ≤ n)]
  rw [one] at h
  omega

private lemma id_le (n : ℕ) : n ≤ a n := increasing.id_le n

private def index (n : ℕ) := Nat.findGreatest (fun i => a i ≤ n) n

private lemma locate {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ index n ∧ a (index n) ≤ n ∧ n < a (index n + 1) := by
  have h : a 1 ≤ n := by rwa [one]
  refine ⟨Nat.le_findGreatest hn h, Nat.findGreatest_spec (P := fun i => a i ≤ n) hn h, ?_⟩
  by_contra! he
  have : index n + 1 ≤ index n :=
    Nat.le_findGreatest ((id_le _).trans he) he
  omega

private lemma plateau {n p : ℕ} (hl : a p ≤ n) (hr : n < a (p + 1)) : inc n = a p := by
  apply le_antisymm _ (le_inc ((id_le p).trans hl) hl)
  apply Finset.sup_le
  intro i _
  split
  · apply increasing.monotone
    exact Nat.le_of_lt_succ (increasing.lt_iff_lt.mp (lt_of_le_of_lt ‹a i ≤ n› hr))
  · omega

/-- In particular the sentinel cannot affect the positive-index recurrence. -/
theorem greatest {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {v | ∃ i : ℕ, 1 ≤ i ∧ v = a i ∧ v ≤ n} (inc n) := by
  obtain ⟨hp, hl, hr⟩ := locate hn
  refine ⟨⟨_, hp, plateau hl hr, inc_le n⟩, ?_⟩
  rintro _ ⟨i, _, rfl, h⟩
  exact le_inc ((id_le _).trans h) h

private lemma loss {n : ℕ} (hn : 1 ≤ n) : n < inc n + index n := by
  obtain ⟨hp, hl, hr⟩ := locate hn
  rw [plateau hl hr]
  rw [step hp] at hr
  exact lt_of_lt_of_le hr (Nat.add_le_add_left (inc_le _) _)

private lemma quadratic {n : ℕ} (hn : 1 ≤ n) : n ^ 2 ≤ 8 * a n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := loss hn
    have hk := id_le (index n)
    obtain ⟨_, hl, hr⟩ := locate hn
    rw [← plateau hl hr] at hk
    rw [step hn]
    nlinarith

private lemma index_bound {n : ℕ} (hn : 1 ≤ n) : (index n : ℝ) ^ 2 ≤ 8 * n := by
  obtain ⟨hp, hl, _⟩ := locate hn
  exact_mod_cast (quadratic hp).trans (Nat.mul_le_mul_left 8 hl)

private lemma inc_bound {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) - inc n ≤ 3 * √n := by
  have h : (n : ℝ) < inc n + (index n : ℝ) := by exact_mod_cast loss hn
  have hs : (index n : ℝ) ≤ 3 * √n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ),
      index_bound hn, Nat.cast_nonneg (α := ℝ) n]
  linarith

/-- Twice the deficit relative to the quadratic main term. -/
def deficit (n : ℕ) : ℝ := (n : ℝ) ^ 2 - 2 * a n

private lemma deficit_step {n : ℕ} (hn : 1 ≤ n) :
    deficit (n + 1) = deficit n + 1 + 2 * ((n : ℝ) - inc n) := by
  unfold deficit
  rw [step hn]
  push_cast
  ring

private lemma bounds {n : ℕ} (hn : 1 ≤ n) :
    -1 ≤ deficit n ∧ deficit n ≤ 7 * n * √n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [deficit]
  | succ n hn ih =>
    have h : (inc n : ℝ) ≤ n := by exact_mod_cast inc_le n
    have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hm : √(n : ℝ) ≤ √(↑(n + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by simp)
    rw [deficit_step hn]
    refine ⟨by linarith, ?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
    push_cast
    linarith [inc_bound hn]

/-- Inside a plateau the increment is fixed, so the deficit is exactly quadratic. -/
theorem within {p : ℕ} (hp : 1 ≤ p) (j : ℕ) (hj : j ≤ inc p) :
    deficit (a p + j) = deficit (a p) + (j : ℝ) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := id_le p
    have he : inc (a p + j) = a p :=
      plateau (by omega) (by rw [step hp]; omega)
    rw [← Nat.add_assoc, deficit_step (by omega : 1 ≤ a p + j), he, ih (by omega)]
    push_cast
    ring

private lemma at_next {p : ℕ} (hp : 1 ≤ p) :
    deficit (a (p + 1)) = deficit (a p) + (inc p : ℝ) ^ 2 := by
  rw [step hp, within hp _ le_rfl]

private lemma squared_loss {p : ℕ} (hp : 1 ≤ p) :
    (p : ℝ) ^ 2 - (inc p : ℝ) ^ 2 ≤ 6 * p * √p := by
  have h : (inc p : ℝ) ≤ p := by exact_mod_cast inc_le p
  calc
    _ = ((p : ℝ) - inc p) * (p + (inc p : ℝ)) := by ring
    _ ≤ 3 * √p * (2 * p) :=
      mul_le_mul (inc_bound hp) (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- Compare the telescoped squares with the sum of squares of the indices. -/
private lemma cubes {p : ℕ} (hp : 1 ≤ p) :
    |(p : ℝ) ^ 3 - 3 * deficit (a p)| ≤ 12 * (p : ℝ) ^ 2 * √p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num [deficit]
  | succ p hp ih =>
    have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have h₂ : (inc p : ℝ) ≤ p := by exact_mod_cast inc_le p
    have h₃ : (inc p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h₂ 2
    have h₄ := Real.one_le_sqrt.mpr h₁
    have h₅ : √(p : ℝ) ≤ √(↑(p + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by simp)
    apply le_trans _ (mul_le_mul_of_nonneg_left h₅ (by positivity))
    rw [at_next hp]
    push_cast
    rw [abs_le] at ih ⊢
    have h₆ := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ p) h₄
    constructor <;> linarith [squared_loss hp]

private lemma reduce_to_index {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, 1 ≤ p ∧ (p : ℝ) ^ 2 ≤ 8 * n ∧
      |(p : ℝ) ^ 2 - 2 * n| ≤ 7 * p * √p ∧
      |3 * deficit n - (p : ℝ) ^ 3| ≤ 15 * (p : ℝ) ^ 2 * √p := by
  obtain ⟨hp, hl, hr⟩ := locate hn
  let p := index n
  let j := n - a p
  have he : a p + j = n := Nat.add_sub_of_le hl
  have hj : j ≤ inc p := by rw [step hp] at hr; unfold j p; omega
  have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h₂ : (j : ℝ) ≤ p := by exact_mod_cast hj.trans (inc_le p)
  have h₃ := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ p) (Real.one_le_sqrt.mpr h₁)
  have h₄ : (a p : ℝ) + j = n := by exact_mod_cast he
  have hb : -1 ≤ deficit p ∧ deficit p ≤ 7 * p * √p := bounds hp
  refine ⟨p, hp, index_bound hn, ?_, ?_⟩
  · unfold deficit at hb
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  · have h := within hp j hj
    rw [he] at h
    have hc : |(p : ℝ) ^ 3 - 3 * deficit (a p)| ≤ 12 * (p : ℝ) ^ 2 * √p := cubes hp
    have hs := pow_le_pow_left₀ (by positivity) h₂ 2
    have hm := le_mul_of_one_le_right (sq_nonneg (p : ℝ)) (Real.one_le_sqrt.mpr h₁)
    rw [abs_le] at hc ⊢
    constructor <;> linarith [sq_nonneg (j : ℝ)]

private lemma cube_distance {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ 3 - y ^ 3| ≤ |x ^ 2 - y ^ 2| * (x + y) := by
  rw [show x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) by ring,
    show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring,
    abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + x * y + y ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ x + y), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)

private lemma compare_cubes {x n : ℝ} (hx : 0 ≤ x) (hn : 0 ≤ n)
    (h : x ^ 2 ≤ 8 * n) (he : |x ^ 2 - 2 * n| ≤ 7 * x * √x) :
    |x ^ 3 - (√(2 * n)) ^ 3| ≤ 210 * n * √(√n) ∧
    15 * x ^ 2 * √x ≤ 240 * n * √(√n) := by
  have h₁ : x ≤ 3 * √n := by nlinarith [sq_sqrt hn, sqrt_nonneg n]
  have h₂ : √x ≤ 2 * √(√n) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_sqrt (sqrt_nonneg n), sqrt_nonneg n]⟩
  have h₃ : √(2 * n) ≤ 2 * √n :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_sqrt hn]⟩
  constructor
  · have hc := cube_distance hx (sqrt_nonneg (2 * n))
    rw [sq_sqrt (by positivity : 0 ≤ 2 * n)] at hc
    refine le_trans hc ?_
    calc
      _ ≤ (7 * (3 * √n) * (2 * √(√n))) * (5 * √n) := by
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 7))
          h₂ (by positivity) (by positivity)
        exact mul_le_mul (he.trans hm) (by linarith) (by positivity) (by positivity)
      _ = 210 * (√n) ^ 2 * √(√n) := by ring
      _ = _ := by rw [sq_sqrt hn]
  · calc
      _ ≤ 15 * (8 * n) * (2 * √(√n)) :=
        mul_le_mul (by linarith) h₂ (by positivity) (by positivity)
      _ = _ := by ring

/-- An explicit form of McEachen's empirical big-O estimate. -/
theorem growth {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (n : ℝ) ^ 2 / 2 - a n ∧
      (n : ℝ) ^ 2 / 2 - a n ≤ 7 / 2 * n * √n := by
  have hu := (bounds (show 1 ≤ n by omega)).2
  unfold deficit at hu
  refine ⟨?_, by linarith⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : 1 ≤ k := by omega
  have hl := (bounds hk).1
  have hi : (inc k : ℝ) ≤ k := by exact_mod_cast inc_le k
  have hd := deficit_step hk
  unfold deficit at hl hd
  linarith

/-- The first correction predicted by achille hui, with an explicit O(n^(5/4)) error. -/
theorem expansion {n : ℕ} (hn : 1 ≤ n) :
    |(n : ℝ) ^ 2 / 2 - a n - n * √(2 * n) / 3| ≤ 75 * n * √(√n) := by
  obtain ⟨p, _, hp, he, hc⟩ := reduce_to_index hn
  obtain ⟨hd, hu⟩ := compare_cubes (by positivity) (by positivity) hp he
  have hq : (√(2 * n)) ^ 3 = 2 * (n : ℝ) * √(2 * n) := by
    rw [pow_succ, sq_sqrt (by positivity)]
  rw [hq, abs_le] at hd
  unfold deficit at hc
  rw [abs_le] at hc ⊢
  constructor <;> linarith

/-- The normalized quadratic deficit has a nonzero limit. -/
theorem correction :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / 2 - a n) / (n * √n)) atTop (𝓝 (√2 / 3)) := by
  have h : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => √(√(n : ℝ))) atTop atTop := Real.tendsto_sqrt_atTop.comp h
  have hr : Tendsto (fun n : ℕ => 75 / √(√(n : ℝ))) atTop (𝓝 0) := h'.const_div_atTop 75
  have he : ∀ᶠ n : ℕ in atTop,
      |((n : ℝ) ^ 2 / 2 - a n) / (n * √n) - √2 / 3| ≤ 75 / √(√n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd : 0 < (n : ℝ) * √n := by positivity
    have hh : 0 < √(√(n : ℝ)) := by positivity
    rw [div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have hmul : 75 / √(√(n : ℝ)) * (n * √n) = 75 * n * √(√n) := by
      rw [div_mul_eq_mul_div, div_eq_iff hh.ne']
      nlinarith [congrArg (fun x : ℝ => n * x) (sq_sqrt (sqrt_nonneg (n : ℝ)))]
    rw [hmul, show (n * √(n : ℝ)) * (√2 / 3) = n * √(2 * n) / 3 by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring]
    exact expansion hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => √2 / 3 - 75 / √(√(n : ℝ))) atTop (𝓝 (√2 / 3)) by
      simpa using (tendsto_const_nhds (x := √2 / 3)).sub hr)
    (show Tendsto (fun n : ℕ => √2 / 3 + 75 / √(√(n : ℝ))) atTop (𝓝 (√2 / 3)) by
      simpa using (tendsto_const_nhds (x := √2 / 3)).add hr)
  · filter_upwards [he] with n h₁
    linarith [(abs_le.mp h₁).1]
  · filter_upwards [he] with n h₁
    linarith [(abs_le.mp h₁).2]

/-- In particular the quadratic term is an asymptotic equivalent. -/
theorem leading :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 1 / 2 - (7 / 2) / √(n : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub (h.const_div_atTop (7 / 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs : 0 < √(n : ℝ) := by positivity
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mpr
    have hmul : (7 / 2) / √(n : ℝ) * n ^ 2 = (7 / 2) * n * √n := by
      rw [div_mul_eq_mul_div, div_eq_iff hs.ne']
      nlinarith [congrArg (fun x : ℝ => n * x) (sq_sqrt h₀.le)]
    rw [sub_mul, hmul]
    linarith [(growth hn).2]
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mpr (by linarith [(growth hn).1])

end
end Quet
