import Sharing.Sharp.Dealer

/-! # The dealer realizes each prescribed primary, in arrival order
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

namespace Adjustment
variable {z : Fin n → F} {β : Plane F} {x : Changes F n}
variable (a : Adjustment T I z β x)
include a

theorem raw (h : Valid T 2) (he : e ∈ T) :
    total z T I e x =
      (∑ i ∈ points T e, (x.1 i + bonus z T (tape T x) e i)) + interior T (tape T x) e := by
  rw [total,interior_value h he a,sum_add_distrib]
  rw [spenders,hidden,←filter_notMem_eq_sdiff,sum_filter,sum_filter,sum_filter]
  apply congrArg (· + ∑ p ∈ inside T I e, x.2.2 p • up F)
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    by_cases m : i ∈ I
    · simp [m,a.primary i m]
    simp [m]
  apply sum_congr rfl
  intro i _
  by_cases u : Uses T i e
  · rw [bonus,if_pos u,if_pos u,private_value he u]
    by_cases m : i ∈ I
    · simp [m,a.reserve i m]
    simp [m]
  simp [bonus,u]

theorem link_sum (h : Valid T 2) (b : Links T v) :
    (∑ i ∈ first T v, (x.1 i + bonus z T (tape T x) (first T v) i)) = β := by
  have he := (in_back.mp b.member).1
  have k : Links T (last (first T v)) := by rwa [advancing b.member]
  have t : Active T I (first T v) := ⟨he,Or.inl k⟩
  have u := a.fits (first T v)
  rwa [observe,if_pos t,if_neg (not_both k),LinearMap.id_apply,LinearMap.id_apply,
    a.raw h he,points,if_pos k,plain_interior (not_both k),add_zero] at u

theorem dealer_base (h : Valid T 2) (v : Fin n) :
    base z T β (tape T x) v = x.1 v := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases l : Links T v
    case neg => rw [base,dif_neg l]; rfl
    rw [first_sum l,sub_eq_iff_eq_add]
    have k := h.mem (in_back.mp l.member).1
    have e := advancing l.member
    have off : v ∉ prev (first T v) := by simp [in_prev,e]
    have drop : bonus z T (tape T x) (first T v) v = 0 := if_neg fun u ↦ off u.1
    have u := a.link_sum h l
    have part : first T v = insert v (prev (first T v)) := by
      unfold prev
      rw [e] at k
      rw [e,insert_erase k]
    have sum_eq := sum_insert (f:=fun i ↦ x.1 i + bonus z T (tape T x) (first T v) i) off
    rw [←part,drop,add_zero,u] at sum_eq
    refine sum_eq.trans ?_
    apply congrArg (x.1 v + ·)
    apply sum_congr rfl
    intro i m
    rw [ih _ (Extra.earlier l m)]

end Adjustment

end
end Incidence
