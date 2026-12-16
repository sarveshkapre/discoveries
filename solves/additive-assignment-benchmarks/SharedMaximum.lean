import AdditiveCeiling

/-! Simultaneous restricted maxima for two score matrices. -/
namespace Assignment
open Finset Equiv
noncomputable section
variable {n : ℕ}

def normalizeAt (B : Table n) (c : Fin n) : Table n :=
  fun i j => B i j - B c j

theorem remove_row_shift (B : Table n) (c : Fin n) (p : Atlas n) :
    total (normalizeAt B c) p = total B p - ∑ j, B c j := by
  unfold total normalizeAt
  rw [sum_sub_distrib,Equiv.sum_comp p (B c)]

def Restricted (B : Table n) (U : Finset (Fin n)) (p : Atlas n) : Prop :=
  ∀ q : Atlas n, (∀ i ∉ U, q i = p i) → q ≠ p → total B q < total B p

lemma transfer_max (M B : Table n) (c : Fin n) (U : Finset (Fin n))
    (h : ∀ i ∈ U, ∀ j, M i j = normalizeAt B c i j)
    (p : Atlas n) (optimal : ∀ q, total M q ≤ total M p)
    (unique : Function.Injective (total B)) : Restricted B U p := by
  intro q fixed ne
  have diff : total M q - total M p =
      total (normalizeAt B c) q - total (normalizeAt B c) p := by
    unfold total
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ U
    · rw [h i hi,h i hi]
    · rw [fixed i hi,sub_self,sub_self]
  rw [remove_row_shift,remove_row_shift] at diff
  exact lt_of_le_of_ne (by linarith only [diff,optimal q]) (fun he => ne (unique he))

theorem simultaneous (B D : Table n) (c : Fin n) (U V : Finset (Fin n))
    (single : ∀ i ∈ U, i ∈ V → i = c)
    (hb : Function.Injective (total B)) (hd : Function.Injective (total D)) :
    ∃ p, Restricted B U p ∧ Restricted D V p := by
  let M : Table n := fun i j => if i ∈ U then normalizeAt B c i j else normalizeAt D c i j
  obtain ⟨p,_,hp⟩ := exists_max_image univ (total M) ⟨Equiv.refl _,mem_univ _⟩
  have hm : ∀ q, total M q ≤ total M p := fun q => hp q (mem_univ _)
  refine ⟨p,transfer_max M B c U ?_ p hm hb,transfer_max M D c V ?_ p hm hd⟩
  · intro i hi j
    simp [M,hi]
  · intro i hi j
    by_cases e : i ∈ U
    · have he := single i e hi
      simp [M,normalizeAt,he]
    · simp [M,e]

end
end Assignment
#print axioms Assignment.transfer_max
#print axioms Assignment.simultaneous
