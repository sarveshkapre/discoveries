import AttainableCounting
import EvenArithmetic

namespace OMA.Lozenge.Attainable

open Finset

private def fixedDirectionAnchor {n : ℕ} (hn : 7 ≤ n) (i : Fin 15) : Anchor n := by
  let x := i.val / 4
  let y := i.val % 4
  have hi := i.isLt
  have hxy : x + y ≤ 5 := by
    dsimp [x, y]
    obtain ⟨i, hi⟩ := i
    dsimp at hi ⊢
    interval_cases i <;> decide
  exact ⟨(⟨x, by omega⟩, ⟨y, by omega⟩, ⟨n - (x + y + 2), by omega⟩), by dsimp; omega⟩

private theorem anchor_coordinates_injective {n : ℕ} (hn : 7 ≤ n) (i j : Fin 15)
    (hx : (fixedDirectionAnchor hn i).val.1.val = (fixedDirectionAnchor hn j).val.1.val)
    (hy : (fixedDirectionAnchor hn i).val.2.1.val = (fixedDirectionAnchor hn j).val.2.1.val) :
    i = j := by
  apply Fin.ext
  change i.val / 4 = j.val / 4 at hx
  change i.val % 4 = j.val % 4 at hy
  omega

private def fixedDirectionTile {n : ℕ} (hn : 7 ≤ n) : Fin 15 ↪ Tile n where
  toFun i := (fixedDirectionAnchor hn i, 0)
  inj' := by
    intro i j h
    exact anchor_coordinates_injective hn i j
      (congrArg (fun p : Tile n => p.1.val.1.val) h)
      (congrArg (fun p : Tile n => p.1.val.2.1.val) h)

/-- Every side in the stencil supports an actual placement of 15 lozenges. -/
theorem attainable_tile_count {n : ℕ} (hn : 7 ≤ n) : Nonempty (Matching n 15) := by
  let t := (univ : Finset (Fin 15)).map (fixedDirectionTile hn)
  refine ⟨⟨t, ?_, ?_⟩⟩
  · simp [t]
  · intro p hp q hq hpq
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    obtain ⟨j,_,rfl⟩ := mem_map.mp hq
    have hij : i ≠ j := fun he => hpq (congrArg (fixedDirectionTile hn) he)
    constructor
    · intro h
      exact hij (anchor_coordinates_injective hn i j
        (congrArg Prod.fst h) (congrArg (fun p : Point => p.2.1) h))
    · intro h
      have hx := congrArg Prod.fst h
      change i.val / 4 + 1 = j.val / 4 + 1 at hx
      exact hij (anchor_coordinates_injective hn i j (Nat.add_right_cancel hx)
        (congrArg (fun p : Point => p.2.1) h))

theorem stencil_attainable (s : ℕ) (hs : s ≤ 30) : Nonempty (Matching (37 - s) 15) :=
  attainable_tile_count (by omega)

theorem difference_mod (order n : ℕ) :
    (difference 15 order n : ZMod 3) =
      ∑ s ∈ range (order+1), weight order s * (Fintype.card (OrbitSet (n-s) 5) : ZMod 3) := by
  simp only [difference, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  apply sum_congr rfl
  intro s _
  unfold weight
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (card_modEq_orbitSet (n-s) 5)]

private def stencil30 : Finset ℕ := {0,3,27,30}

private theorem stencil30_subset : stencil30 ⊆ range 31 := by decide

private theorem weight30_out (s : ℕ) (hs : s ∈ range 31) (h : s ∉ stencil30) :
    weight 30 s = 0 := by
  rw [mem_range] at hs
  interval_cases s <;>
    first
    | exact False.elim (h (by decide))
    | unfold weight
      rw [Nat.choose_eq_descFactorial_div_factorial]
      decide

theorem attainable_diff_mod
    (h7 : Fintype.card (OrbitSet 7 5) = 1326)
    (h10 : Fintype.card (OrbitSet 10 5) = 421352)
    (h34 : Fintype.card (OrbitSet 34 5) = 420273319904)
    (h37 : Fintype.card (OrbitSet 37 5) = 1006285011686) :
    (difference 15 30 37 : ZMod 3) = 1 := by
  rw [difference_mod]
  have h := sum_subset stencil30_subset
    (f := fun s => weight 30 s * (Fintype.card (OrbitSet (37-s) 5) : ZMod 3)) (by
      intro s hs ho
      rw [weight30_out s hs ho, zero_mul])
  rw [← h]
  simp only [stencil30, sum_insert, mem_insert, mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
    or_self, sum_singleton, Nat.reduceSub]
  rw [h7, h10, h34, h37]
  unfold weight
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem attainable_diff_ne
    (h7 : Fintype.card (OrbitSet 7 5) = 1326)
    (h10 : Fintype.card (OrbitSet 10 5) = 421352)
    (h34 : Fintype.card (OrbitSet 34 5) = 420273319904)
    (h37 : Fintype.card (OrbitSet 37 5) = 1006285011686) :
    difference 15 30 37 ≠ sextupleFactorial 15 := by
  intro h
  have hc := attainable_diff_mod h7 h10 h34 h37
  rw [h] at hc
  exact (show (sextupleFactorial 15 : ZMod 3) ≠ 1 by decide) hc

#print axioms attainable_tile_count
#print axioms attainable_diff_ne

end OMA.Lozenge.Attainable
