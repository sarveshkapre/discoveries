import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density one for the cube-completion comparison

David A. Corneth's question in A277803. The enumeration starts at 1.
We give a bound with an arbitrary splitting parameter and the
corresponding epsilon statement on the original index range.
-/

open Finset

namespace CubeDensity

def Free (x : ℕ) : Prop := 0 < x ∧ ∀ d > 1, ¬d ^ 3 ∣ x

def Larger (x : ℕ) : Prop :=
  ∀ k > 0, (∃ t : ℕ, t ^ 3 = x * k) → x < k

noncomputable section

open scoped Classical

/-- A failed comparison forces a large square divisor. -/
private theorem shape {x : ℕ} (hx : Free x) (hn : ¬Larger x) :
    ∃ d b : ℕ, 0 < b ∧ b ≤ d ∧ x = d ^ 2 * b := by
  unfold Larger at hn
  push Not at hn
  obtain ⟨k, hk, ⟨t, e⟩, le⟩ := hn
  have hx0 := hx.1
  have ht : 0 < t := by
    by_contra! h
    have : 0 < t ^ 3 := e.symm ▸ (Nat.mul_pos hx0 hk)
    rw [show t = 0 by omega] at this
    simp at this
  obtain ⟨g, d, c, hg, cop, ex, et⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left t hx0)
  rw [et, ex] at e
  have dv : d ∣ g ^ 2 := by
    apply (cop.pow_right 3).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    refine ⟨k, ?_⟩
    calc
      g * (c ^ 3 * g ^ 2) = (c * g) ^ 3 := by ring
      _ = d * g * k := e
      _ = g * d * k := by ring
  have sq : Squarefree d := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp h
    have pg : p ∣ g := hp.dvd_of_dvd_pow ((dvd_mul_right p p).trans (h.trans dv))
    apply hx.2 p hp.one_lt
    rw [ex, pow_succ, sq]
    exact mul_dvd_mul h pg
  obtain ⟨b, rfl⟩ := (sq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dv
  have hd : 0 < d := Nat.pos_of_mul_pos_right hg
  have hb : 0 < b := Nat.pos_of_mul_pos_left hg
  have hc : 0 < c := Nat.pos_of_mul_pos_right (show 0 < c * (d * b) by rw [← et]; exact ht)
  refine ⟨d, b, hb, ?_, by rw [ex]; ring⟩
  have ek : k = c ^ 3 * b * (d * b) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hg)
    rw [← e]
    ring
  rw [ek, ex] at le
  have h' := Nat.le_of_mul_le_mul_right le hg
  exact (Nat.le_mul_of_pos_left b (by positivity : 0 < c ^ 3)).trans h'

private def multiples (N e L : ℕ) :=
  (Icc 1 N).filter (fun x => ∃ d > L, d ^ e ∣ x)

/-- An integer telescope. For squares take (e,c) = (2,1).
For cubes take (e,c) = (3,2). -/
private theorem tail (N e c L : ℕ) (he : 0 < e)
    (hc : ∀ d ≥ 2, c * d ^ 2 ≤ d ^ e) (hl : 0 < L) :
    c * (multiples N e L).card ≤ N / L := by
  suffices ∀ m : ℕ, N ≤ L + m → c * (multiples N e L).card ≤ N / L from
    this N (by omega)
  intro m
  induction m generalizing L with
  | zero =>
    intro h
    have eq : multiples N e L = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hi, d, hd, dv⟩ := mem_filter.mp hx
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
      have := (Nat.le_self_pow (by omega : e ≠ 0) d).trans (Nat.le_of_dvd h₁ dv)
      omega
    simp [eq]
  | succ m ih =>
    intro h
    let d := L + 1
    have hd : 2 ≤ d := by unfold d; omega
    have pd : 0 < d ^ e := by positivity
    let s := (Icc 1 (N / d ^ e)).image (d ^ e * ·)
    have hs : s.card ≤ N / d ^ e := by
      apply le_trans card_image_le
      simp
    have sub : multiples N e L ⊆ s ∪ multiples N e d := by
      intro x hx
      obtain ⟨hi, a, ha, dv⟩ := mem_filter.mp hx
      by_cases had : d < a
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, a, had, dv⟩)
      have ad : a = d := by unfold d at *; omega
      subst a
      obtain ⟨q, rfl⟩ := dv
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
      have q0 : 0 < q := Nat.pos_of_mul_pos_left h₁
      exact mem_union_left _ (mem_image.mpr
        ⟨q, mem_Icc.mpr ⟨q0, (Nat.le_div_iff_mul_le pd).mpr (by rwa [mul_comm])⟩, rfl⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    have small : c * s.card * d ≤ N / d := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc
        _ = s.card * (c * d ^ 2) := by ring
        _ ≤ N / d ^ e * d ^ e := Nat.mul_le_mul hs (hc d hd)
        _ ≤ N := Nat.div_mul_le_self _ _
    have prev := ih (L := d) (by omega) (by unfold d; omega)
    refine (Nat.mul_le_mul_left c bound).trans ?_
    rw [mul_add]
    apply le_trans (Nat.add_le_add_left prev _)
    rw [Nat.le_div_iff_mul_le hl]
    calc
      _ ≤ (N / d) * d := by unfold d at *; nlinarith
      _ ≤ N := Nat.div_mul_le_self _ _

private theorem abundant (m : ℕ) : m ≤ Nat.count Free (2 * m + 1) := by
  have h := tail (2 * m) 3 2 1 (by decide) (fun d hd => by
    rw [pow_succ, mul_comm (2 : ℕ)]; exact Nat.mul_le_mul_left _ hd) (by decide)
  rw [Nat.div_one] at h
  have sub : ((Icc 1 (2 * m)).filter (fun x => ¬Free x)) ⊆ multiples (2 * m) 3 1 := by
    intro x hx
    obtain ⟨hi, hn⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hi, ?_⟩
    by_contra! h'
    exact hn ⟨(mem_Icc.mp hi).1, h'⟩
  rw [Nat.count_eq_card_filter_range]
  have pos : ((Icc 1 (2 * m)).filter Free) ⊆ ((range (2 * m + 1)).filter Free) := by
    intro x hx
    obtain ⟨hi, f⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2), f⟩
  have eq := card_filter_add_card_filter_not (s := Icc 1 (2 * m)) Free
  rw [Nat.card_Icc] at eq
  apply le_trans _ (card_le_card pos)
  have := card_le_card sub
  omega

private theorem infinite : (Set.ofPred Free).Infinite := by
  intro hf
  have h := abundant (hf.toFinset.card + 1)
  rw [Nat.count_eq_card_filter_range] at h
  have sub : ((range (2 * (hf.toFinset.card + 1) + 1)).filter Free) ⊆ hf.toFinset :=
    fun _ hx => hf.mem_toFinset.mpr (mem_filter.mp hx).2
  exact (Nat.not_succ_le_self _) (h.trans (card_le_card sub))

/-- Zero-based enumeration. The term c(i) is A004709(i+1). -/
def c (i : ℕ) := Nat.nth Free i

private theorem first_bound {m i : ℕ} (h : i < m) : c i ≤ 2 * m :=
  Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (h.trans_le (abundant m)))

private theorem feasible (x : ℕ) : ∃ k > 0, ∃ t : ℕ, t ^ 3 = x * k := by
  by_cases h : x = 0
  · exact ⟨1, by decide, 0, by simp [h]⟩
  exact ⟨x ^ 2, by positivity, x, by ring⟩

/-- Least positive multiplier completing a cube. -/
def multiplier (x : ℕ) := Nat.find (feasible x)

private theorem comparison (x : ℕ) : x < multiplier x ↔ Larger x := by
  constructor
  · intro h k hk he
    exact lt_of_lt_of_le h (Nat.find_min' (feasible x) ⟨hk, he⟩)
  · intro h
    obtain ⟨pos, e⟩ := Nat.find_spec (feasible x)
    exact h _ pos e

/-- Number of successful comparisons at the first m one-based indices. -/
def wins (m : ℕ) := ((range m).filter (fun i => c i < multiplier (c i))).card

theorem finite_bound (m L : ℕ) (hL : 0 < L) :
    wins m ≤ m ∧ m ≤ wins m + L ^ 2 + 2 * m / L := by
  let miss := (range m).filter (fun i => ¬c i < multiplier (c i))
  let pairs := (Icc 1 L ×ˢ Icc 1 L).image (fun q : ℕ × ℕ => q.1 ^ 2 * q.2)
  have small : pairs.card ≤ L ^ 2 := by
    apply le_trans card_image_le
    simp [card_product, pow_two]
  have big := tail (2 * m) 2 1 L (by decide) (fun d _ => by simp) hL
  rw [one_mul] at big
  have sub : miss.image c ⊆ pairs ∪ multiples (2 * m) 2 L := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hr, hn⟩ := mem_filter.mp hi
    have hc : Free (c i) := Nat.nth_mem_of_infinite infinite i
    obtain ⟨d, b, hb, le, eq⟩ := shape hc (mt (comparison _).mpr hn)
    by_cases h : d ≤ L
    · apply mem_union_left
      exact mem_image.mpr ⟨(d,b), mem_product.mpr
        ⟨mem_Icc.mpr ⟨by omega, h⟩, mem_Icc.mpr ⟨hb, by omega⟩⟩, eq.symm⟩
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hc.1, first_bound (mem_range.mp hr)⟩, d, by omega, b, eq⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ (show Function.Injective c from Nat.nth_injective infinite)] at bound
  have sum : wins m + miss.card = m :=
    (card_filter_add_card_filter_not (s := range m) _).trans (card_range m)
  omega

/-- Corneth's density question on 1 ≤ n < m, with denominator m. -/
theorem density_one (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → |(wins (m - 1) : ℝ) / m - 1| < ε := by
  obtain ⟨L, hL⟩ := exists_nat_gt (4 / ε)
  rw [div_lt_iff₀ hε] at hL
  have hl : 0 < L := Nat.pos_of_ne_zero (by intro e; norm_num [e] at hL)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((L : ℝ) ^ 2 + 1) / ε)
  rw [div_lt_iff₀ hε] at hN
  refine ⟨N + 1, fun m hm => ?_⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨up, lo⟩ := finite_bound (m - 1) L hl
  let q := 2 * (m - 1) / L
  have qle : q * L ≤ 2 * m := (Nat.div_mul_le_self _ _).trans (by omega)
  have hq : (q : ℝ) * L ≤ 2 * m := by exact_mod_cast qle
  have hq' : 2 * (q : ℝ) ≤ m * ε := by
    apply le_of_mul_le_mul_right _ (show 0 < (L : ℝ) by positivity)
    linarith [mul_lt_mul_of_pos_right hL hm']
  have large : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
  have gap : (m : ℝ) ≤ wins (m - 1) + (L : ℝ) ^ 2 + q + 1 := by
    exact_mod_cast (show m ≤ wins (m - 1) + L ^ 2 + q + 1 by unfold q; omega)
  have top : (wins (m - 1) : ℝ) ≤ m :=
    by exact_mod_cast (show wins (m - 1) ≤ m by omega)
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hm']
    linarith [mul_le_mul_of_nonneg_right large hε.le]
  · have : (wins (m - 1) : ℝ) / m ≤ 1 := (div_le_one hm').mpr top
    linarith

end
end CubeDensity
