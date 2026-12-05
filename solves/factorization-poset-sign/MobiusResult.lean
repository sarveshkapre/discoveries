import MobiusChecked

namespace FactorPoset

open Finset

private theorem certificate_injective :
    Set.InjOn (fun i => (certificateTable i).state) (Set.Iio certificateSize) := by
  intro i hi j hj he
  have hinc : ∀ i, i+1 < certificateSize →
      stateCode 93313 (certificateTable i).state < stateCode 93313 (certificateTable (i+1)).state :=
    fun i h => (checkedIndex i (by omega)).2 h
  rcases lt_trichotomy i j with h | h | h
  · exact ((code_strict_on hinc h hj).ne (congrArg (stateCode 93313) he)).elim
  · exact h
  · exact ((code_strict_on hinc h hi).ne (congrArg (stateCode 93313) he.symm)).elim

private theorem certificate_rows : ∀ i < certificateSize, GoodRow certificateTable i :=
  fun i h => (checkedIndex i h).1

theorem primeFactorization_93312 :
    (93312:ℕ).primeFactorsList = List.replicate 7 2 ++ List.replicate 6 3 := by
  decide +kernel

private theorem bottom_state : (certificateTable 1751).state = (93312:ℕ).primeFactorsList := by
  rw [primeFactorization_93312]
  decide +kernel

theorem mobius_93312 : mobiusTop (93312:ℕ).primeFactorsList = -57 := by
  have hi : (1751:ℕ) < certificateSize := by decide
  have h := certificate_correct certificate_rows certificate_injective hi
    (certificateTable 1751).state.length le_rfl
  have hvalue : (certificateTable 1751).value = -57 := by decide +kernel
  change mobiusTop (certificateTable 1751).state = (certificateTable 1751).value at h
  rwa [bottom_state,hvalue] at h

private theorem table_count {c : Table} {i k size : ℕ}
    (hv : ∀ j < size, GoodRow c j) (hinj : Set.InjOn (fun j => (c j).state) (Set.Iio size))
    (hi : i+1=size) (hlength : (c i).state.length ≤ k)
    (hbits : ∀ j < size, (c i).reachable.testBit j) :
    (depth k (c i).state).card=size := by
  have hi' : i<size := by omega
  have he : (range size).image (fun j => (c j).state)=depth k (c i).state := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨j,hm,hx⟩
      have h := mem_range.mp hm
      apply mem_depth_complete hlength
      exact (reachable_certificate hv hi' x).mpr ⟨j,by omega,hx,hbits j h⟩
    · intro hx
      obtain ⟨j,hjl,hjx,_⟩ := (reachable_certificate hv hi' x).mp (mem_depth_sound hx)
      exact ⟨j,mem_range.mpr (hjl.trans_lt hi'),hjx⟩
  rw [← he,card_image_of_injOn,card_range]
  exact fun j hj l hl h => hinj (mem_range.mp hj) (mem_range.mp hl) h

theorem factorization_count_93312 :
    (depth 13 (93312:ℕ).primeFactorsList).card = 1752 := by
  have hmask : (certificateTable 1751).reachable=2^1752-1 := by decide +kernel
  have hlength : (certificateTable 1751).state.length ≤ 13 := by decide +kernel
  have hbits : ∀ j < certificateSize, (certificateTable 1751).reachable.testBit j := by
    intro j hj
    rw [hmask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hj
  have h := table_count certificate_rows certificate_injective (i:=1751) (k:=13) (by decide) hlength hbits
  rw [bottom_state] at h
  exact h

def conjecturedSign : Prop :=
  ∀ n : ℕ, 1 < n →
    0 ≤ (-1:ℤ)^(n.primeFactorsList.length+1)*mobiusTop n.primeFactorsList

theorem conjecturedSign_false : ¬conjecturedSign := by
  intro h
  have hsign := h 93312 (by decide)
  rw [mobius_93312,primeFactorization_93312] at hsign
  norm_num at hsign

theorem mirzavaziri_yaqubi_conjecture8_false :
    ¬(conjecturedSign ∧ ∀ p k : ℕ, p.Prime → 3 ≤ k →
      mobiusTop (p^k).primeFactorsList=0) := fun h => conjecturedSign_false h.1

#print axioms mobius_93312
#print axioms factorization_count_93312
#print axioms mirzavaziri_yaqubi_conjecture8_false

end FactorPoset
