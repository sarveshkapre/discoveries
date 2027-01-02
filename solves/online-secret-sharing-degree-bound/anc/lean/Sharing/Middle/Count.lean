import Sharing.Middle.Words

/-! # The two packets must have room for three full keys and one further block
-/
namespace Middle
open Module Hyper Finset OnlineLinear
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]
variable {n p b : ℕ} [NeZero n] {D : Scheme F n U V K} {a i j c x : Fin n} {Q : Edge n}

namespace Samples
variable {u : BlockAt D i x c p} {w : Test D i x a c}
variable (h : Samples Q u w)
include h

theorem three :
    ∀ z, ∃ v ∈ u.residual Q, ((w.S-w.X).prod (w.B.prod w.X)) v = z := by
  apply layers
  · intro s
    obtain ⟨r,hr,d,e⟩ := h.xc s
    exact ⟨r,hr,by rw [LinearMap.sub_apply,d,e,sub_zero]⟩
  intro pair
  have a : ∀ y, ∃ v ∈ u.residual Q ⊓ LinearMap.ker (w.S-w.X), w.B v = y := by
    intro s
    obtain ⟨r,hr,t,q,b⟩ := h.ac s
    exact ⟨r,⟨hr,LinearMap.mem_ker.mpr (by rw [LinearMap.sub_apply,t,q,sub_self])⟩,b⟩
  have b : ∀ z, ∃ v ∈ u.residual Q ⊓ LinearMap.ker (w.S-w.X),
      w.B v = 0 ∧ w.X v = z := by
    intro s
    obtain ⟨r,hr,t,q,b⟩ := h.ab s
    exact ⟨r,⟨hr,LinearMap.mem_ker.mpr (by rw [LinearMap.sub_apply,t,q,sub_self])⟩,b,q⟩
  obtain ⟨v,hv,e⟩ := layers _ _ _ a b pair
  exact ⟨v,hv.1,LinearMap.mem_ker.mp hv.2,e⟩

theorem two :
    ∀ z, ∃ v ∈ u.residual Q, ((w.S-w.X).prod (w.S-w.B)) v = z := by
  apply layers
  · intro s
    obtain ⟨r,hr,d,e⟩ := h.xc s
    exact ⟨r,hr,by rw [LinearMap.sub_apply,d,e,sub_zero]⟩
  intro s
  obtain ⟨r,hr,d,e,b⟩ := h.ab s
  exact ⟨r,hr,by rw [LinearMap.sub_apply,d,e,sub_self],by rw [LinearMap.sub_apply,d,b,sub_zero]⟩

variable [FiniteDimensional F V] [FiniteDimensional F K]

theorem minimum (q : peers Q i x c) : 3*finrank F K + p ≤ dim (Space D i x Q) := by
  have m := dim_onto _ _ h.three
  rw [finrank_prod,finrank_prod] at m
  have l := Submodule.finrank_map_le ((w.S-w.X).prod (w.B.prod w.X)) (u.residual Q)
  have d : dim (u.residual Q) + p = dim (Space D i x Q) :=
    deduct u.cut (u.all_blocks q)
  rw [←d]
  apply Nat.add_le_add_right
  rw [show 3*finrank F K = finrank F K + (finrank F K + finrank F K) by omega,←m]
  exact l

end Samples

end
end Middle
