import Whole

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

/-- The entire interval above any input containing w, including inputs where w repeats. -/
theorem cube_result {l k : State} (hl : l.Pairwise (· ≤ ·)) (hk : k.Pairwise (· ≤ ·))
    (h : ∀ a ∈ l, 1 < a) (hm : w ∈ l) (he : l.prod = w^2*p^3) (hp : p.Prime)
    (u : Coarsens l k) :
    mobiusTop k = (-1:ℤ)^(k.length-1) *
      ((((k:Bag).countPerms / k.length : ℕ):ℤ) + if Extra w p k then 1 else 0) ∧
    |mobiusTop k| ≤ ((l.prod/w : ℕ):ℤ)^2 := by
  have hw := h w hm
  obtain ⟨x,hx⟩ := exists_cons_of_mem (mem_coe.mpr hm)
  have hh : High 1 (l : Bag) := fun a ha => h a (mem_coe.mp ha)
  rw [hx,high_cons] at hh
  have prod : l.prod = w*x.prod := by rw [← Multiset.prod_coe,hx,prod_cons]
  rw [prod,sq,mul_assoc] at he
  have g : up (w ::ₘ x) (k:Bag) := by
    rw [←hx]
    exact (of_up (x:=(l:Bag)) (l:=k) (by rwa [line_coe hl])).1
  have ans := cube_cone hw hp hh.2 (Nat.eq_of_mul_eq_mul_left (show 0<w by omega) he) g
  rw [prod,Nat.mul_div_cancel_left _ (show 0<w by omega)]
  have ck : card (k:Bag) = k.length := by simpa only [line_coe hk] using (len_line (k:Bag)).symm
  rw [value,line_coe hk,prediction,average,ck] at ans
  exact ans

#print axioms cube_result
end
end FactorPoset.Filter
