import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The slope of Cloitre's even-hit sequence (OEIS A080704)

Starting from the membership rule, compute the effect of one gap on
the next level. Two prefix identities give an affine equation for the
third iterate, from which a quantitative slope estimate follows.
-/

namespace EvenHits

open Filter Topology Real

/-- Zero is a sentinel. Membership is tested only among earlier indices. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 =>
    let x := a (n + 1)
    if ∃ i : Fin (n + 2), a i.val = n + 2 then x + 2 - x % 2 else x + 3
termination_by n => n
decreasing_by all_goals omega

def Hit (k : ℕ) : Prop := ∃ i < k, a i = k

private lemma step {n : ℕ} (hn : 1 ≤ n) :
    (Hit (n + 1) → a (n + 1) = a n + 2 - a n % 2) ∧
    (¬Hit (n + 1) → a (n + 1) = a n + 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1]
  have he : Hit (k + 1 + 1) ↔ ∃ i : Fin (k + 2), a i.val = k + 2 :=
    ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨_, i.isLt, h⟩⟩
  rw [he, a]
  split_ifs with h <;> simp [h]

private lemma gap (n : ℕ) :
    a (n + 1) = a n + 1 ∨ a (n + 1) = a n + 2 ∨ a (n + 1) = a n + 3 := by
  by_cases hz : n = 0
  · subst n
    simp [a]
  by_cases h : Hit (n + 1)
  · have := (step (by omega : 1 ≤ n)).1 h
    omega
  exact Or.inr (Or.inr ((step (by omega : 1 ≤ n)).2 h))

theorem growth (n : ℕ) : 2 * n + a n % 2 ≤ a n ∧ a n ≤ 3 * n := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simp [a]
    by_cases h : Hit (n + 1)
    · rw [(step (by omega : 1 ≤ n)).1 h]
      omega
    · rw [(step (by omega : 1 ≤ n)).2 h]
      omega

theorem increasing : StrictMono a := strictMono_nat_of_lt_succ fun n => by
  have := gap n
  omega

/-- Reading only the known prefix agrees with membership in the full sequence. -/
theorem membership {k : ℕ} (hk : 1 ≤ k) : Hit k ↔ ∃ i, 1 ≤ i ∧ a i = k := by
  constructor
  · rintro ⟨i, _, hi⟩
    have hz : i ≠ 0 := by rintro rfl; simp [a] at hi; omega
    exact ⟨i, by omega, hi⟩
  · rintro ⟨i, hi, rfl⟩
    have := growth i
    exact ⟨i, by omega, rfl⟩

/-- The increment on a hit implements exactly the least strictly larger even integer. -/
theorem original_rule {n : ℕ} (hn : 1 ≤ n) :
    ((∃ i, 1 ≤ i ∧ a i = n + 1) →
      IsLeast {t | a n < t ∧ t % 2 = 0} (a (n + 1))) ∧
    ((¬∃ i, 1 ≤ i ∧ a i = n + 1) → a (n + 1) = a n + 3) := by
  rw [← membership (by omega : 1 ≤ n + 1)]
  refine ⟨fun h => ?_, (step hn).2⟩
  rw [(step hn).1 h]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rintro t ⟨ht, he⟩
  omega

private lemma hit_next (n : ℕ) : Hit (a (n + 1)) := by
  have := growth (n + 1)
  exact ⟨n + 1, by omega, rfl⟩

private lemma miss {n k : ℕ} (h₀ : a n < k) (h₁ : k < a (n + 1)) : ¬Hit k := by
  rintro ⟨i, _, rfl⟩
  have := increasing.lt_iff_lt.mp h₀
  have := increasing.lt_iff_lt.mp h₁
  omega

/-- Count the gaps of size two, including the initial step from the sentinel. -/
private def twos : ℕ → ℕ
  | 0 => 0
  | n + 1 => twos n + if a (n + 1) = a n + 2 then 1 else 0

private lemma twos_step (n : ℕ) : twos (n + 1) =
    twos n + if a (n + 1) = a n + 2 then 1 else 0 := rfl

/-- The two counts corresponding to the gap images 2, 31, 332. -/
private lemma prefix_counts {n : ℕ} (hn : 1 ≤ n) :
    a (a n) + n + twos n = 3 * a n ∧ twos (a n) + twos n = n + 2 ∧ a (a n) % 2 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h₁ : a 1 = 2 := by rw [a]
    have h₂ := (step (by decide : 1 ≤ 1)).1 (show Hit 2 from ⟨1, by decide, h₁⟩)
    simp [twos, h₁, h₂, show a 0 = 0 by rw [a]]
  | succ n hn ih =>
    have hp : 1 ≤ a n := by have := growth n; omega
    have h := hit_next n
    rw [twos_step n]
    rcases gap n with hg | hg | hg
    · rw [hg] at h ⊢
      rw [twos_step (a n), (step hp).1 h]
      split_ifs <;> omega
    · have hm := (step hp).2 (miss (n := n) (k := a n + 1) (by omega) (by omega))
      rw [hg] at h ⊢
      rw [twos_step (a n + 1), twos_step (a n), (step (by omega : 1 ≤ a n + 1)).1 h, hm]
      split_ifs <;> omega
    · have hm := (step hp).2 (miss (n := n) (k := a n + 1) (by omega) (by omega))
      have hm' := (step (by omega : 1 ≤ a n + 1)).2
        (miss (n := n) (k := a n + 2) (by omega) (by omega))
      rw [hg] at h ⊢
      rw [twos_step (a n + 2), twos_step (a n + 1), twos_step (a n),
        (step (by omega : 1 ≤ a n + 2)).1 h, hm', hm]
      split_ifs <;> omega

/-- Eliminate the gap count from the prefix identities at n and a(n). -/
theorem iterate {n : ℕ} (hn : 1 ≤ n) :
    a (a (a n)) + 2 * n + 2 = 2 * a (a n) + 2 * a n := by
  have h := prefix_counts hn
  have h' := prefix_counts (by have := growth n; omega : 1 ≤ a n)
  omega

/-- The affine equation picks out a cubic root strictly above the proposed value. -/
def Root (c : ℝ) : Prop :=
  2481 / 1000 ≤ c ∧ c ≤ 2482 / 1000 ∧ c ^ 3 - 2 * c ^ 2 - 2 * c + 2 = 0

theorem root_exists : ∃ c, Root c := by
  let f (x : ℝ) := x ^ 3 - 2 * x ^ 2 - 2 * x + 2
  have h : Continuous f := by unfold f; fun_prop
  have h₀ : 0 ∈ Set.Icc (f (2481 / 1000)) (f (2482 / 1000)) := by
    norm_num [f, Set.mem_Icc]
  obtain ⟨c, ⟨hl, hu⟩, he⟩ := intermediate_value_Icc (by norm_num) h.continuousOn h₀
  exact ⟨c, hl, hu, he⟩

private lemma lipschitz {i j : ℕ} (h : i ≤ j) : a j ≤ a i + 3 * (j - i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have := gap j
    omega

/-- A double iterate is at most eight places behind each index from four on. -/
private lemma bracket {m : ℕ} (hm : 4 ≤ m) :
    ∃ n, 1 ≤ n ∧ a (a n) ≤ m ∧ m ≤ a (a n) + 8 := by
  let p (n : ℕ) := a (a n) ≤ m
  have h₁ : p 1 := by
    have h := (step (by decide : 1 ≤ 1)).1 (show Hit 2 from ⟨1, by decide, by rw [a]⟩)
    simpa [p, show a 1 = 2 by rw [a], h] using hm
  let n := Nat.findGreatest p m
  have hn : 1 ≤ n := Nat.le_findGreatest (by omega) h₁
  have hl : a (a n) ≤ m := Nat.findGreatest_spec (by omega) h₁
  have hn' : n + 1 ≤ m := by have := growth n; have := growth (a n); omega
  have hu : ¬a (a (n + 1)) ≤ m := Nat.findGreatest_is_greatest
    (P := p) (show n < n + 1 by omega) hn'
  have h₂ := lipschitz (increasing.monotone (show n ≤ n + 1 by omega))
  have h₃ := gap n
  exact ⟨n, hn, hl, by omega⟩

private def err (c : ℝ) (n : ℕ) := (a n : ℝ) - c * n

/-- Cancel the main term of the third iterate by the equation for the slope. -/
private lemma transport {c : ℝ} (hc : Root c) {n : ℕ} (hn : 1 ≤ n) :
    err c (a (a n)) = (2 - c) * err c (a n) + (2 + 2 * c - c ^ 2) * err c n - 2 := by
  have hi : (a (a (a n)) : ℝ) + 2 * n + 2 = 2 * (a (a n) : ℝ) + 2 * a n := by
    exact_mod_cast iterate hn
  unfold err
  have h := congrArg (fun x : ℝ => x * n) hc.2.2
  linarith

private lemma coefficients {c : ℝ} (hc : Root c) :
    |2 - c| ≤ 1 / 2 ∧ |2 + 2 * c - c ^ 2| ≤ 5 / 6 := by
  obtain ⟨hl, hu, _⟩ := hc
  have hx : 0 ≤ c := by linarith
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) hx
  have h₂ := mul_nonneg (sub_nonneg.mpr hu) hx
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

private lemma close {c : ℝ} (hc : Root c) {i m : ℕ} (hi : i ≤ m) (hm : m ≤ i + 8) :
    |err c m - err c i| ≤ 24 := by
  have ha : (a i : ℝ) ≤ a m := by exact_mod_cast increasing.monotone hi
  have hb : (a m : ℝ) ≤ a i + 24 := by
    exact_mod_cast (show a m ≤ a i + 24 by have := lipschitz hi; omega)
  have hx : (i : ℝ) ≤ m := by exact_mod_cast hi
  have hy : (m : ℝ) ≤ i + 8 := by exact_mod_cast hm
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ c by linarith [hc.1])
  have h₂ := mul_le_mul_of_nonneg_left hy (show 0 ≤ c by linarith [hc.1])
  unfold err
  apply abs_le.mpr
  constructor <;> linarith [hc.2.1]

private lemma gains {n m : ℕ} (h : a (a n) ≤ m) :
    √(a n : ℝ) ≤ (3 / 4) * √(m : ℝ) ∧ √(n : ℝ) ≤ (1 / 2) * √(m : ℝ) := by
  have h₁ : 2 * (a n : ℝ) ≤ m := by
    exact_mod_cast (show 2 * a n ≤ m by have := growth (a n); omega)
  have h₂ : 4 * (n : ℝ) ≤ m := by
    exact_mod_cast (show 4 * n ≤ m by have := growth (a n); have := growth n; omega)
  constructor <;> apply Real.sqrt_le_iff.mpr <;> refine ⟨by positivity, ?_⟩ <;>
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]

/-- A uniform sublinear error bound, including n = 0. -/
theorem error_bound {c : ℝ} (hc : Root c) (m : ℕ) :
    |(a m : ℝ) - c * m| ≤ 160 * √(m : ℝ) := by
  change |err c m| ≤ _
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · simp [hz, err, a]
    have hr : 1 ≤ √(m : ℝ) := Real.le_sqrt_of_sq_le (by
      rw [one_pow]
      exact_mod_cast (show 1 ≤ m by omega))
    by_cases hm : m < 4
    · have hx : (a m : ℝ) ≤ 9 := by
        exact_mod_cast (show a m ≤ 9 by have := growth m; omega)
      have hy : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
      have hb := mul_le_mul_of_nonneg_left hy (show 0 ≤ c by linarith [hc.1])
      have hp := mul_nonneg (show 0 ≤ c by linarith [hc.1]) (Nat.cast_nonneg (α := ℝ) m)
      unfold err
      apply abs_le.mpr
      constructor <;> linarith [hc.2.1, Nat.cast_nonneg (α := ℝ) (a m)]
    obtain ⟨n, hn, hl, hu⟩ := bracket (by omega : 4 ≤ m)
    have h₀ := growth n
    have h₁ := growth (a n)
    have hs := gains hl
    have h₂ := mul_le_mul (coefficients hc).1
      ((ih (a n) (by omega)).trans (mul_le_mul_of_nonneg_left hs.1 (by norm_num)))
      (abs_nonneg _) (by norm_num)
    have h₃ := mul_le_mul (coefficients hc).2
      ((ih n (by omega)).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)))
      (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h₂ h₃
    obtain ⟨he, hf⟩ := abs_le.mp h₂
    obtain ⟨hg, hh⟩ := abs_le.mp h₃
    obtain ⟨hi, hj⟩ := abs_le.mp (close hc hl hu)
    have ht := transport hc hn
    exact abs_le.mpr ⟨by linarith only [hr, he, hg, hi, ht], by linarith only [hr, hf, hh, hj, ht]⟩

theorem slope {c : ℝ} (hc : Root c) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 c) := by
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hz := hs.const_div_atTop 160
  have hl : Tendsto (fun n : ℕ => c - 160 / √(n : ℝ)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub hz
  have hu : Tendsto (fun n : ℕ => c + 160 / √(n : ℝ)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add hz
  have hb : ∀ᶠ n : ℕ in atTop, c - 160 / √(n : ℝ) ≤ (a n : ℝ) / n ∧
      (a n : ℝ) / n ≤ c + 160 / √(n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have he : 160 / √(n : ℝ) * n = 160 * √(n : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hp).ne', mul_assoc,
        ← sq, sq_sqrt hp.le]
    rw [le_div_iff₀ hp, div_le_iff₀ hp, sub_mul, add_mul, he]
    obtain ⟨h₁, h₂⟩ := abs_le.mp (error_bound hc n)
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem exact_limit : ∃! c, Root c ∧ Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := root_exists
  exact ⟨c, ⟨hc, slope hc⟩, fun _ hx => tendsto_nhds_unique hx.2 (slope hc)⟩

theorem refutation :
    ¬Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (62 / 25)) := by
  obtain ⟨c, hc⟩ := root_exists
  intro h
  have := tendsto_nhds_unique (slope hc) h
  linarith [hc.1]

end EvenHits
