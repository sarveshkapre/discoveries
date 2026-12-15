import PairedRoots
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


theorem fork (hw : 1<w) (ha : 1<a) (ab : a<b) (hx : High 1 x)
    (sz : card x = 5) (np : w*a ∉ x) (nq : w*b ∉ x) (ni : i ∉ x)
    (hi : 1 < i) (sm : i<w)
    (u : up x (w*b ::ₘ a ::ₘ i ::ₘ 0)) (v : up x (w*a ::ₘ b ::ₘ i ::ₘ 0))
    (nz : Krow w (output w a b i 0) x ≠ 0) :
    Krow w (output w a b i 0) x = -1 ∧ ¬up x (w ::ₘ a ::ₘ b ::ₘ i ::ₘ 0) := by
  let A := w*b ::ₘ a ::ₘ i ::ₘ (0:Bag)
  let B := w*a ::ₘ b ::ₘ i ::ₘ (0:Bag)
  let C := w ::ₘ a ::ₘ b ::ₘ i ::ₘ (0:Bag)
  have ca : up C A := by simpa only [C,A,cons_swap] using (join w b (a ::ₘ i ::ₘ 0)).reach
  have cb : up C B := (join w a _).reach
  have ht : w ∉ w*a ::ₘ w*b ::ₘ i ::ₘ (0:Bag) := by
    simp [(grow hw ha).ne,(grow hw (ha.trans ab)).ne,sm.ne.symm]
  have hf : Free w (i ::ₘ (0:Bag)) := below_free (by simp [Below,sm]) (by simp [High,hi])
  have transform : ∀ d, (∀ z, up x z → (up z d ↔ up z A ∧ up z B)) →
      Krow w (output w a b i 0) x = point A x + point B x - point d x := by
    intro d g
    apply identify_Krow w _ x (fun y => point A y + point B y - point d y)
    intro z hz
    have path : up (w ::ₘ z) (output w a b i 0) ↔ up z A ∨ up z B := by
      simpa only [output,A,B,cons_swap a (w*b),cons_swap b (w*a)] using
        (double_path (z:=z) hw ht hf)
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,point_sum,point_sum,point_sum,
      if_congr path rfl rfl,if_congr (g z hz) rfl rfl]
    split_ifs <;> first | decide | tauto
  have na : x ≠ A := by intro e;rw [e] at sz;simp [A] at sz
  have nb : x ≠ B := by intro e;rw [e] at sz;simp [B] at sz
  have nc : x ≠ C := by intro e;rw [e] at sz;simp [C] at sz
  have no : ¬up x C := by
    intro m
    apply nz
    have e := transform C (by
      intro z hz
      constructor
      · exact fun q => ⟨q.trans ca,q.trans cb⟩
      rintro ⟨r,s⟩
      by_cases neq : x = z
      · rwa [←neq]
      rw [meet_three hw ha ab hx sz np nq ni hz neq r s] )
    simp [e,point,na,nb,nc]
  refine ⟨?_,no⟩
  have e := transform x (by
    intro z hz
    constructor
    · exact fun q => ⟨q.trans u,q.trans v⟩
    rintro ⟨r,s⟩
    by_cases neq : x = z
    · rw [neq]
    have f := meet_three hw ha ab hx sz np nq ni hz neq r s
    rw [f] at hz
    exact (no hz).elim)
  simp [e,point,na,nb]

#print axioms fork
end Reverse

end
end FactorPoset.Filter
