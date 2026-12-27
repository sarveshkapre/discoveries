import Count
import Periodic
import Pair

open Finset
namespace SignedGreedy

variable {r : Rule} {a : ℕ → ℤ}

/-- Only the two tests for the newly completed expression, prior to
checking old marks. -/
def Fresh (r : Rule) (a : ℕ → ℤ) (n : ℕ) (x : ℤ) :=
  r.h ≤ n+1 → r.mark a (n+1-r.h) x ≠ x ∧
    ∀ j ≤ n, r.mark a (n+1-r.h) x ≠ a j

/-- A uniform bound on consecutive rejections by new expressions suffices,
even if the old marks themselves have no known period. -/
theorem bounded_of_fresh (g : Greedy r a) (hs : r.total = 1)
    {B : ℤ} (bp : 0 ≤ B)
    (fresh : ∀ n x, a n < x → ∃ y, x ≤ y ∧ y ≤ x+B ∧ Fresh r a n y) :
    ∃ G : ℤ, ∀ n, gap a n ≤ G := by
  let M := r.mass+B+r.cost*(B+1)+1
  have cp := cost_pos r hs.ge
  have wp := mass_pos r hs.ge
  have mp : 1 ≤ M := by
    have := Int.mul_pos cp (show 0 < B+1 by omega)
    unfold M; omega
  refine ⟨M*M, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! large
    let l := a n + r.mass*M
    let u := a n + M*M
    let s := (range n).filter fun i => i+r.h ≤ n ∧ l < r.old a i ∧ r.old a i ≤ u
    have np : a n ≤ l := by
      have := Int.mul_pos wp (show 0 < M by omega); unfold l; omega
    have long (i) (hi : i ∈ s) : M ≤ a (i+r.h)-a i := by
      obtain ⟨hn, hlo, _⟩ := (mem_filter.mp hi).2
      have before := g.mono.monotone (show i ≤ n by omega)
      have err := Rule.old_deviation g i hs.ge
      rw [abs_le, hs, one_mul] at err
      unfold l Rule.mass at hlo
      apply Int.le_of_mul_le_mul_left _ wp
      unfold Rule.mass; rw [hs] at hlo ⊢
      linarith [err.2]
    have bound := count_long g hs.ge mp ih s
      (by
        intro i hi
        obtain ⟨hn, hlo, hhi⟩ := (mem_filter.mp hi).2
        exact ⟨hn, by omega, hhi⟩) long
    let tag : ℕ × ℤ → ℤ := fun p => r.old a p.1 - p.2
    have sub : Ioc l (u-B) ⊆ (s ×ˢ Ioc (-1) B).image tag := by
      intro x hx
      obtain ⟨xl, xu⟩ := mem_Ioc.mp hx
      obtain ⟨y, yl, yu, ok⟩ := fresh n x (by omega)
      have hit : ∃ i, i+r.h ≤ n ∧ r.old a i = y := by
        by_contra! miss
        have := g.least n y (by omega) ⟨miss, ok⟩
        unfold gap at large
        unfold u at xu
        omega
      obtain ⟨i, hi, h⟩ := hit
      have := r.width
      refine mem_image.mpr ⟨(i,y-x), mem_product.mpr ⟨?_, mem_Ioc.mpr (by dsimp; omega)⟩, ?_⟩
      · apply mem_filter.mpr
        exact ⟨mem_range.mpr (by dsimp; omega), hi, by dsimp; omega, by dsimp; omega⟩
      · dsimp [tag]; omega
    have enough : l ≤ u-B := by
      have e : r.mass+B ≤ M := by
        have := Int.mul_pos cp (show 0 < B+1 by omega)
        unfold M; omega
      unfold l u
      linarith [Int.mul_le_mul_of_nonneg_right e (show 0 ≤ M by omega),
        Int.mul_le_mul_of_nonneg_left mp bp]
    have card := Int.ofNat_le.mpr ((card_le_card sub).trans card_image_le)
    rw [card_product, Int.natCast_mul, Int.card_Ioc_of_le _ _ enough,
      Int.card_Ioc_of_le _ _ (by omega : -1 ≤ B)] at card
    have cap := Int.mul_le_mul_of_nonneg_right bound (show 0 ≤ B+1 by omega)
    have eq : M*M = (r.mass+B+r.cost*(B+1)+1)*M := rfl
    unfold u l at card
    linarith [Int.mul_le_mul_of_nonneg_left mp bp]

theorem front_periodic {u : ℤ} {hu : u ≠ 0} (g : Greedy (pair u hu) a)
    (hp : 2 ≤ u) : PeriodicGaps a := by
  have s : (pair u hu).total = 1 := by simp [Rule.total, pair]
  obtain ⟨G, hG⟩ := bounded_of_fresh g s (B := 0) le_rfl (by
    intro n x hx
    refine ⟨x, le_rfl, by omega, ?_⟩
    intro _
    have big : x < (pair u hu).mark a (n+1-(pair u hu).h) x := by
      simp only [pair, Rule.mark, sum_range_one, Nat.add_zero, Nat.add_sub_cancel]
      linarith [Int.mul_le_mul_of_nonneg_right hp (show 0 ≤ x-a n by omega)]
    exact ⟨ne_of_gt big, fun j hj => ne_of_gt ((g.mono.monotone hj).trans_lt (hx.trans big))⟩)
  exact periodic_of_bounded g s hG

/-- Conjecture 1.20 for *every* two-term rule with nonzero endpoints. -/
theorem pair_periodic {u : ℤ} {hu : u ≠ 0} (g : Greedy (pair u hu) a)
    (left : 1-u ≠ 0) : PeriodicGaps a := by
  by_cases pos : 2 ≤ u
  · exact front_periodic g pos
  · have neg : u < 0 := by omega
    have s : (pair u hu).total = 1 := by simp [Rule.total, pair]
    have negRule : Greedy (pair (-(-u)) (by omega)) a := by simpa using g
    exact periodic_of_bounded g s (back_bound (t := -u) negRule (by omega))

end SignedGreedy
