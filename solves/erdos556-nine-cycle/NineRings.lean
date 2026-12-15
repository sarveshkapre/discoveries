import Mathlib

/-! Six explicit witnesses on the interval [0,32]. Only four differences
    need to have a uniform color on all edges of that difference. -/
namespace NineRings

def space (i : Fin 4) : ℕ := 2^i.val

def examples (i j : Fin 4) : List ℕ :=
  match i.val, j.val with
  | 0,1 => [0,1,3,5,7,8,6,4,2]
  | 0,2 => [0,1,2,3,7,11,12,8,4]
  | 0,3 => [0,1,2,3,4,5,6,7,8]
  | 1,2 => [0,2,6,10,14,16,12,8,4]
  | 1,3 => [0,2,4,6,14,22,24,16,8]
  | _,_ => [0,4,12,20,28,32,24,16,8]

def links (l : List ℕ) : List (ℕ × ℕ) := l.zip (l.drop 1 ++ l.take 1)

set_option maxHeartbeats 2000000 in
theorem cases_ok : ∀ i j : Fin 4, i < j →
    (examples i j).length = 9 ∧ (examples i j).Nodup ∧
    (∀ x ∈ examples i j, x ≤ 32) ∧
    ∀ e ∈ links (examples i j),
      e.1 ≤ 32 ∧ e.2 ≤ 32 ∧
      (Nat.dist e.1 e.2 = space i ∨ Nat.dist e.1 e.2 = space j) := by
  decide

theorem nine (edge : ℕ → ℕ → Fin 3) (color : Fin 4 → Fin 3)
    (flat : ∀ i u v, u ≤ 32 → v ≤ 32 → Nat.dist u v = space i → edge u v = color i) :
    ∃ (l : List ℕ) (c : Fin 3), l.length = 9 ∧ l.Nodup ∧
      (∀ x ∈ l, x ≤ 32) ∧ ∀ e ∈ links l, edge e.1 e.2 = c := by
  obtain ⟨i,j,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by simp)
  have pair : ∃ a b, a < b ∧ color a = color b := by
    rcases lt_or_gt_of_ne h with v|v
    · exact ⟨i,j,v,e⟩
    · exact ⟨j,i,v,e.symm⟩
  obtain ⟨a,b,hlt,he⟩ := pair
  obtain ⟨len,nod,bd,ok⟩ := cases_ok a b hlt
  refine ⟨examples a b,color a,len,nod,bd,?_⟩
  intro f hf
  obtain ⟨u,v,hf'⟩ := ok f hf
  rcases hf' with l|r
  · exact flat a _ _ u v l
  · exact (flat b _ _ u v r).trans he.symm

#print axioms cases_ok
#print axioms nine
end NineRings
