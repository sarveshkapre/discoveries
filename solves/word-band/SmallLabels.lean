import Permute
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


set_option maxHeartbeats 2500000

lemma four_2_2 : Four 2 2 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Fits value expected average
    change mobiusTop (line (↑[2,2,12] : Bag)) = _
    rw [ordered_line (k:=[2,2,12]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[2,2,2,6] : Bag)) = _
    rw [ordered_line (k:=[2,2,2,6]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[2,2,3,4] : Bag)) = _
    rw [ordered_line (k:=[2,2,3,4]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[2,2,2,2,3] : Bag)) = _
    rw [ordered_line (k:=[2,2,2,2,3]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel

lemma four_3_2 : Four 3 2 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Fits value expected average
    change mobiusTop (line (↑[3,3,12] : Bag)) = _
    rw [ordered_line (k:=[3,3,12]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[3,3,2,6] : Bag)) = _
    rw [ordered_line (k:=[2,3,3,6]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[3,3,3,4] : Bag)) = _
    rw [ordered_line (k:=[3,3,3,4]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[3,3,2,2,3] : Bag)) = _
    rw [ordered_line (k:=[2,2,3,3,3]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel

lemma four_4_2 : Four 4 2 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Fits value expected average
    change mobiusTop (line (↑[4,4,12] : Bag)) = _
    rw [ordered_line (k:=[4,4,12]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[4,4,2,6] : Bag)) = _
    rw [ordered_line (k:=[2,4,4,6]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[4,4,3,4] : Bag)) = _
    rw [ordered_line (k:=[3,4,4,4]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[4,4,2,2,3] : Bag)) = _
    rw [ordered_line (k:=[2,2,3,4,4]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel

lemma four_6_2 : Four 6 2 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Fits value expected average
    change mobiusTop (line (↑[6,6,12] : Bag)) = _
    rw [ordered_line (k:=[6,6,12]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[6,6,2,6] : Bag)) = _
    rw [ordered_line (k:=[2,6,6,6]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[6,6,3,4] : Bag)) = _
    rw [ordered_line (k:=[3,4,6,6]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[6,6,2,2,3] : Bag)) = _
    rw [ordered_line (k:=[2,2,3,6,6]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel

lemma four_12_2 : Four 12 2 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Fits value expected average
    change mobiusTop (line (↑[12,12,12] : Bag)) = _
    rw [ordered_line (k:=[12,12,12]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[12,12,2,6] : Bag)) = _
    rw [ordered_line (k:=[2,6,12,12]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[12,12,3,4] : Bag)) = _
    rw [ordered_line (k:=[3,4,12,12]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[12,12,2,2,3] : Bag)) = _
    rw [ordered_line (k:=[2,2,3,12,12]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel

lemma four_5_2 : Four 5 2 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Fits value expected average
    change mobiusTop (line (↑[5,5,12] : Bag)) = _
    rw [ordered_line (k:=[5,5,12]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[5,5,2,6] : Bag)) = _
    rw [ordered_line (k:=[2,5,5,6]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[5,5,3,4] : Bag)) = _
    rw [ordered_line (k:=[3,4,5,5]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[5,5,2,2,3] : Bag)) = _
    rw [ordered_line (k:=[2,2,3,5,5]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel

lemma two_2_2 : Two 2 2 := by
  refine ⟨?_,?_⟩
  · unfold Fits value expected average
    change mobiusTop (line (↑[2,2,4] : Bag)) = _
    rw [ordered_line (k:=[2,2,4]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[2,2,2,2] : Bag)) = _
    rw [ordered_line (k:=[2,2,2,2]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel

lemma two_4_2 : Two 4 2 := by
  refine ⟨?_,?_⟩
  · unfold Fits value expected average
    change mobiusTop (line (↑[4,4,4] : Bag)) = _
    rw [ordered_line (k:=[4,4,4]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[4,4,2,2] : Bag)) = _
    rw [ordered_line (k:=[2,2,4,4]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel

lemma two_2_3 : Two 2 3 := by
  refine ⟨?_,?_⟩
  · unfold Fits value expected average
    change mobiusTop (line (↑[2,2,9] : Bag)) = _
    rw [ordered_line (k:=[2,2,9]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  · unfold Fits value expected average
    change mobiusTop (line (↑[2,2,3,3] : Bag)) = _
    rw [ordered_line (k:=[2,2,3,3]) (by decide) (by norm_num)]
    simp only [count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel

#print axioms four_5_2
#print axioms two_2_3
end
end FactorPoset.Filter
