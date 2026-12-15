import Mathlib

namespace SixPointPacking

/-- Six-subset packings. Distinct indices cannot label the same six-subset. -/
structure Packing (v b : ℕ) where
  block : Fin b → Finset (Fin v)
  card_block : ∀ i, (block i).card = 6
  overlaps : ∀ i j, i ≠ j → ((block i) ∩ (block j)).card ≤ 1

variable {v b : ℕ}

theorem point_degree (P : Packing v b) (x : Fin v) :
    (Finset.univ.filter (fun i => x ∈ P.block i)).card ≤ (v-1)/5 := by
  let I := Finset.univ.filter (fun i => x ∈ P.block i)
  let X := Finset.univ.erase x
  let rel (i : Fin b) (y : Fin v) := y ∈ P.block i
  have rows (i) (hi : i ∈ I) : 5 ≤ (X.bipartiteAbove rel i).card := by
    have hx : x ∈ P.block i := (Finset.mem_filter.mp hi).2
    have eq : X.bipartiteAbove rel i = (P.block i).erase x := by
      ext y; simp [X, Finset.bipartiteAbove,rel]
    rw [eq,Finset.card_erase_of_mem hx,P.card_block]
  have cols (y) (hy : y ∈ X) : (I.bipartiteBelow rel y).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    by_contra hne
    have e := Finset.card_le_one.mp (P.overlaps i j hne) y
    simp only [I,Finset.mem_bipartiteBelow,Finset.mem_filter,Finset.mem_univ,true_and,
      rel] at hi hj
    exact (Finset.mem_erase.mp hy).1
      (e (Finset.mem_inter.mpr ⟨hi.2,hj.2⟩) x (Finset.mem_inter.mpr ⟨hi.1,hj.1⟩))
  have total := Finset.card_mul_le_card_mul rel rows cols
  have hx : X.card = v-1 := by simp [X,Finset.card_erase_of_mem]
  rw [hx,mul_one] at total
  exact Nat.le_div_iff_mul_le (by decide) |>.2 total

theorem johnson (P : Packing v b) : 6*b ≤ v*((v-1)/5) := by
  let rel (i : Fin b) (y : Fin v) := y ∈ P.block i
  have rows (i : Fin b) (_ : i ∈ Finset.univ) :
      6 ≤ (Finset.univ.bipartiteAbove rel i).card := by
    have eq : Finset.univ.bipartiteAbove rel i = P.block i := by
      ext y; simp [Finset.bipartiteAbove,rel]
    rw [eq,P.card_block]
  have total := Finset.card_mul_le_card_mul (s:=Finset.univ) (t:=Finset.univ)
    rel rows (fun y _ => point_degree P y)
  simpa [Nat.mul_comm] using total

theorem minimum_length (P : Packing v b) (hb : 100 ≤ b) : 56 ≤ v := by
  by_contra! h
  have ha : (v-1)/5 ≤ 10 := by omega
  have hbound := (johnson P).trans (Nat.mul_le_mul (show v ≤ 55 by omega) ha)
  omega

end SixPointPacking

#print axioms SixPointPacking.minimum_length
