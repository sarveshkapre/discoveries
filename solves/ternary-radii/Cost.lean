import Float
/-! The same affine statistic controls every queried symbol on every row. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section

variable {J : Type} [Fintype J] {p q r : Point J}

def loss (p : Point J) : Point J := fun j c => 1 - p j c

def test (a : J → Color) : Point J := fun j c => if c = a j then 1 else 0

lemma stat_test (a : J → Color) (p : Point J) :
    stat (test a) p = ∑ j, p j (a j) := by simp [stat, test]

omit [Fintype J] in
lemma Valid.le (hp : Valid p) (j : J) (c : Color) : p j c ≤ 1 :=
  (single_le_sum (fun t _ => hp.nonneg j t) (mem_univ c)).trans_eq (hp.mass j)

lemma distance (hp : Valid p) (hq : Valid q) (a : J → Color) :
    |stat (test a) q - stat (test a) p| ≤ stat (loss p) q := by
  rw [stat_test, stat_test, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  have h : q j (a j) - p j (a j) =
      ∑ c, ((if c = a j then 1 else 0) - p j (a j)) * q j c := by
    simp [sub_mul, sum_sub_distrib, ← mul_sum, hq.mass]
  rw [h]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro c _
  rw [abs_mul, abs_of_nonneg (hq.nonneg _ _)]
  apply mul_le_mul_of_nonneg_right _ (hq.nonneg _ _)
  unfold loss
  split
  · next e => rw [e, abs_of_nonneg (sub_nonneg.mpr (hp.le _ _))]
  · next ne =>
    simp only [zero_sub, abs_neg, abs_of_nonneg (hp.nonneg _ _)]
    have hpair := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({c,a j} : Finset Color)) (fun t _ _ => hp.nonneg j t)
    rw [sum_pair ne, hp.mass] at hpair
    linarith

def width (p : Point J) (j : J) : ℕ := (univ.filter (fun c => p j c ≠ 0)).card

lemma total_width (p : Point J) : ∑ j, width p j = (live p).card := by
  unfold width live
  simp only [card_filter, Fintype.sum_prod_type]

omit [Fintype J] in
lemma width_pos (hp : Valid p) (j : J) : 0 < width p j := by
  by_contra! h
  have he : ∀ c, p j c = 0 := by
    intro c
    by_contra g
    have : 0 < width p j := card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,g⟩⟩
    omega
  have hm := hp.mass j
  simp [he] at hm

omit [Fintype J] in
lemma fixed (hp : Valid p) (h : Refines q p) (hq : Valid q) (j : J)
    (e : width p j = 1) : ∃ c, p j c = 1 ∧ q j c = 1 ∧ ∀ b, b ≠ c → q j b = 0 := by
  obtain ⟨c,hc⟩ := card_eq_one.mp e
  have g : ∀ b, b ≠ c → p j b = 0 := by
    intro b ne
    by_contra he
    have hh : b ∈ univ.filter (fun t => p j t ≠ 0) := mem_filter.mpr ⟨mem_univ _,he⟩
    rw [hc, mem_singleton] at hh
    exact ne hh
  have f : ∀ b, b ≠ c → q j b = 0 := fun b n => h j b (g b n)
  refine ⟨c, ?_, ?_, f⟩
  · simpa [sum_eq_single_of_mem c (mem_univ c) (fun b _ => g b)] using hp.mass j
  · simpa [sum_eq_single_of_mem c (mem_univ c) (fun b _ => f b)] using hq.mass j

omit [Fintype J] in
lemma expense (hp : Valid p) (j : J) :
    2 * (∑ c, loss p j c * p j c) + 1 ≤ (width p j : ℚ) := by
  by_cases e : width p j = 1
  · obtain ⟨c,he,_,f⟩ := fixed hp (fun _ _ => id) hp j e
    rw [sum_eq_single_of_mem c (mem_univ _) (fun b _ ne => by rw [f b ne, mul_zero])]
    simp [loss, he, e]
  have two : (2 : ℚ) ≤ width p j := by exact_mod_cast (show 2 ≤ width p j by
    have := width_pos hp j
    omega)
  have h : 4 * (∑ c, loss p j c * p j c) ≤ (width p j : ℚ) := by
    unfold width
    rw [mul_sum, ← sum_boole]
    apply sum_le_sum
    intro c _
    unfold loss
    split
    · linarith [sq_nonneg (2 * p j c - 1)]
    · next n => simp [not_not.mp n]
  linarith

def Budget (p : Point J) (d : ℕ) := (live p).card ≤ Fintype.card J + d

lemma total_expense (hp : Valid p) {d : ℕ} (hb : Budget p d) :
    2 * stat (loss p) p ≤ (d : ℚ) := by
  have hs := sum_le_sum (s := univ) (fun j _ => expense hp j)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_one, card_univ,
      ← Nat.cast_sum, total_width] at hs
  unfold Budget at hb
  have h : ((live p).card : ℚ) ≤ (Fintype.card J : ℚ) + d := by exact_mod_cast hb
  unfold stat
  linarith

lemma integral (hp : Valid p) (hb : Budget p 0) :
    ∃ w : J → Color, p = test w := by
  have hw (j : J) : width p j = 1 := by
    by_contra ne
    have hs := sum_lt_sum (s := univ) (f := fun _ : J => 1) (g := width p)
      (fun i _ => width_pos hp i) ⟨j,mem_univ _,by have := width_pos hp j; omega⟩
    rw [total_width, sum_const, smul_eq_mul, mul_one, card_univ] at hs
    unfold Budget at hb
    omega
  choose w hw' using fun j => fixed hp (fun _ _ => id) hp j (hw j)
  refine ⟨w,?_⟩
  funext j c
  unfold test
  split
  · next e => rw [e, (hw' j).1]
  · next e => exact (hw' j).2.2 c e

#print axioms total_expense
#print axioms integral
end
end Ternary
