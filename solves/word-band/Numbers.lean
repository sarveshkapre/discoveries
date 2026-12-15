import Tables

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

lemma ordered_line {l k : State} (h : l.Perm k) (hk : k.Pairwise (· ≤ ·)) :
    line (l:Bag) = k := by rw [coe_eq_coe.mpr h,line_coe hk]

set_option maxHeartbeats 1000000

lemma numbers23 : Table 2 3 1 (-3) 2 := by
  refine ⟨?_,?_,?_⟩
  · change mobiusTop (line (↑[2,2,27] : Bag)) = _
    rw [ordered_line (k:=[2,2,27]) (by decide) (by norm_num)]
    decide +kernel
  · change mobiusTop (line (↑[2,2,3,9] : Bag)) = _
    rw [ordered_line (k:=[2,2,3,9]) (by decide) (by norm_num)]
    decide +kernel
  · change mobiusTop (line (↑[2,2,3,3,3] : Bag)) = _
    rw [ordered_line (k:=[2,2,3,3,3]) (by decide) (by norm_num)]
    decide +kernel

lemma numbers22 : Table 2 2 1 (-1) 0 := by
  refine ⟨?_,?_,?_⟩
  · change mobiusTop (line (↑[2,2,8] : Bag)) = _
    rw [ordered_line (k:=[2,2,8]) (by decide) (by norm_num)]
    decide +kernel
  · change mobiusTop (line (↑[2,2,2,4] : Bag)) = _
    rw [ordered_line (k:=[2,2,2,4]) (by decide) (by norm_num)]
    decide +kernel
  · change mobiusTop (line (↑[2,2,2,2,2] : Bag)) = _
    rw [ordered_line (k:=[2,2,2,2,2]) (by decide) (by norm_num)]
    decide +kernel

lemma numbers42 : Table 4 2 1 (-1) 2 := by
  refine ⟨?_,?_,?_⟩
  · change mobiusTop (line (↑[4,4,8] : Bag)) = _
    rw [ordered_line (k:=[4,4,8]) (by decide) (by norm_num)]
    decide +kernel
  · change mobiusTop (line (↑[4,4,2,4] : Bag)) = _
    rw [ordered_line (k:=[2,4,4,4]) (by decide) (by norm_num)]
    decide +kernel
  · change mobiusTop (line (↑[4,4,2,2,2] : Bag)) = _
    rw [ordered_line (k:=[2,2,2,4,4]) (by decide) (by norm_num)]
    decide +kernel

lemma numbers82 : Table 8 2 0 (-3) 2 := by
  refine ⟨?_,?_,?_⟩
  · change mobiusTop (line (↑[8,8,8] : Bag)) = _
    rw [ordered_line (k:=[8,8,8]) (by decide) (by norm_num)]
    decide +kernel
  · change mobiusTop (line (↑[8,8,2,4] : Bag)) = _
    rw [ordered_line (k:=[2,4,8,8]) (by decide) (by norm_num)]
    decide +kernel
  · change mobiusTop (line (↑[8,8,2,2,2] : Bag)) = _
    rw [ordered_line (k:=[2,2,2,8,8]) (by decide) (by norm_num)]
    decide +kernel

theorem table_cases (hw : 1<w) (hp : p.Prime) :
    (w=p ∧ Table w p 1 (-1) 0) ∨
    (w=p^2 ∧ Table w p 1 (-1) 2) ∨
    (w=p^3 ∧ Table w p 0 (-3) 2) ∨
    (¬w ∣ p^3 ∧ Table w p 1 (-3) 2) := by
  by_cases h : w ∣ p^3
  · obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow hp).mp h
    interval_cases k
    · simp at e;omega
    · left
      rw [e]
      exact ⟨pow_one p,pure_map (i:=1) hp.one_lt (by decide) numbers22⟩
    · exact .inr (.inl ⟨e,by rw [e];exact pure_map (i:=2) hp.one_lt (by decide) numbers42⟩)
    · exact .inr (.inr (.inl ⟨e,by rw [e];exact pure_map (i:=3) hp.one_lt (by decide) numbers82⟩))
  exact .inr (.inr (.inr ⟨h,nondiv_map hw hp.one_lt h numbers23⟩))

#print axioms table_cases
end
end FactorPoset.Filter
