import Bridge
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def eraseFour (z _ : Bag) := z.erase 4

theorem fourth_paid (hw : 1 < w) (bc : 4*c = i) (ad : 2*d = i)
    (cj : c*j = w*2) (dj : d*j = w*4)
    (hi : High 4 (c ::ₘ d ::ₘ j ::ₘ r)) (lt : Below w (supply 2 4 c d j r))
    (sm : i < w) (nx : i ∉ supply 2 4 c d j r) :
    ViaExchange eraseFour (w ::ₘ before c d j r) (output w 2 4 i r) := by
  let S := w ::ₘ before c d j r
  let D := supply 2 4 c d j r
  let T := output w 2 4 i r
  let B := w ::ₘ 2 ::ₘ c ::ₘ d ::ₘ j ::ₘ r
  let Z := w ::ₘ D
  have e : Z = 4 ::ₘ B := by simp only [Z,D,B,supply,cons_swap]
  have f : S = 2 ::ₘ 2 ::ₘ B := by simp only [S,B,before,cons_swap]
  have u : eraseFour Z T = B := by rw [eraseFour,e,erase_cons_head]
  have m : ∀ a ∈ D, a ≤ w := fun a ha => (lt a ha).le
  have hy : High 1 D := high_cons.mpr ⟨by decide,high_cons.mpr ⟨by decide,high_down hi (by decide)⟩⟩
  have ne : Z ≠ T := by
    intro g
    have h := congrArg Multiset.card g
    simp [Z,T,D,supply,output] at h;omega
  have sign : coeff Z T = -1 := (coeff_eq m ne).trans
    (exchange hw (by decide : 1 < 2) (by decide : 2 < 4) bc ad cj dj hy lt sm nx rfl)
  have p := maxima hw (by decide : 1 < 2) (by decide : 2 < 4) sm
    (show Below w r from fun a ha => lt a (by simp [supply,ha]))
  have E : Exchange Z T := ⟨w,2,4,c,d,i,j,r,rfl,rfl,p.1,p.2,bc,ad,cj,dj,
    by rw [sign];norm_num⟩
  have h := (new_term hw bc ad cj dj hi lt sm nx).2.2.2.1
  change coeff S T = 1 at h
  refine ⟨Z,E,?_,?_,?_,?_⟩
  · change up S Z
    rw [f,e];exact (join 2 2 B).reach
  · change eraseFour Z T ≤ Z
    rw [u,e];exact le_cons_self _ _
  · change eraseFour Z T ≤ S
    rw [u,f];exact (le_cons_self _ _).trans (le_cons_self _ _)
  change |(coeff S T:ℝ)| * spread (Z - eraseFour Z T) ≤ 12 * 2^(card S-card Z)
  have g : Z - B = 4 ::ₘ 0 := by
    rw [e,←show (4 ::ₘ (0:Bag))+B = 4 ::ₘ B by simp,add_tsub_cancel_right]
  rw [h,u,g,e,f,spread]
  have sz : card (2 ::ₘ 2 ::ₘ B) - card (4 ::ₘ B) = 1 := by simp
  rw [sz]
  have l : (composites (4 ::ₘ 0)).card ≤ 1 := by
    exact (Finset.card_filter_le _ _).trans ((toFinset_card_le _).trans (by simp))
  have r1 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) l
  norm_num at r1 ⊢
  linarith

#print axioms fourth_paid
end Reverse

end
end FactorPoset.Filter
