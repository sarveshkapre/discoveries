import Sharing.Model.Families

/-! # One correction for an entire family of rows

A row is a finite set of addresses. A private address occurs only in that
row. All addresses of any nonempty row with no private address are assumed
to have identical columns. Two such rows that meet must agree in target.

Choose one representative per forced column, then correct every remaining
row at a private address. A row with no terms must have target zero.
-/
namespace Extra
open Finset
noncomputable section
open scoped Classical
variable {V X F : Type} [Fintype V] [AddCommGroup F] (R : V → Finset X)

def column (x : X) := univ.filter fun v ↦ x ∈ R v
@[simp] theorem sees {x : X} {v : V} : v ∈ column R x ↔ x ∈ R v := by simp [column]

def Single (v : V) := ∃ x ∈ R v, column R x = {v}
def Rigid := ∀ v, ¬Single R v → ∀ x ∈ R v, ∀ y ∈ R v, column R x = column R y

theorem balance_rows (r : Rigid R) (b : V → F)
    (zero : ∀ v, ¬(R v).Nonempty → b v = 0)
    (agree : ∀ v w, ¬Single R v → ¬Single R w → ∀ x ∈ R v, x ∈ R w → b v = b w) :
    ∃ f : X → F, (∀ v, ∑ x ∈ R v, f x = b v) ∧
      ∀ x, (∀ v, x ∉ R v) → f x = 0 := by
  let pay (x : X) : F :=
    if h : ∃ v, ¬Single R v ∧ x ∈ R v then b h.choose else 0
  have due {x v} (hv : ¬Single R v) (hx : x ∈ R v) : pay x = b v := by
    have h : ∃ w, ¬Single R w ∧ x ∈ R w := ⟨v,hv,hx⟩
    rw [show pay x = b h.choose from dif_pos h]
    exact agree _ _ h.choose_spec.1 hv _ h.choose_spec.2 hx
  let pick (k : Finset V) (x : X) :=
    if h : ∃ y, column R y = k then x = h.choose else False
  let a (x : X) : F := if pick (column R x) x then pay x else 0
  have plain (v : V) (ne : (R v).Nonempty) (hard : ¬Single R v) :
      ∑ x ∈ R v, a x = b v := by
    obtain ⟨y,hy⟩ := ne
    have some : ∃ z, column R z = column R y := ⟨y,rfl⟩
    have hx := some.choose_spec
    have vis : some.choose ∈ R v := (sees R).mp (by rw [hx,sees]; exact hy)
    rw [sum_eq_single_of_mem some.choose vis]
    · simp only [a,hx,pick,dif_pos some,if_pos]
      exact due hard vis
    · intro x mx ne
      simp only [a,r v hard x mx y hy,pick,dif_pos some,if_neg ne]
  let tweak (v : V) := b v - ∑ x ∈ R v, a x
  let add (x : X) : F :=
    if h : ∃ v, ∃ k : Single R v, k.choose = x then tweak h.choose else 0
  have term (x : X) (v : V) (hx : x ∈ R v) :
      add x = if ∃ k : Single R v, k.choose = x then tweak v else 0 := by
    unfold add
    split
    · next q =>
      obtain ⟨k,eq⟩ := q.choose_spec
      have p : v = q.choose := by
        have z := (sees R).mpr hx
        rw [←eq,k.choose_spec.2,mem_singleton] at z
        exact z
      rw [p,if_pos (show ∃ k : Single R q.choose, k.choose = x from ⟨k,eq⟩)]
    · next q => exact (if_neg (fun h ↦ q ⟨v,h⟩)).symm
  let f := fun x ↦ if (column R x).Nonempty then a x + add x else 0
  refine ⟨f,?_,?_⟩
  · intro v
    by_cases ne : (R v).Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne, sum_empty, zero v ne]
    have sum : ∑ x ∈ R v, f x = (∑ x ∈ R v, a x) + ∑ x ∈ R v, add x := by
      rw [←sum_add_distrib]
      exact sum_congr rfl (fun x hx ↦ if_pos ⟨v,(sees R).mpr hx⟩)
    rw [sum]
    by_cases k : Single R v
    · rw [sum_eq_single_of_mem (f:=add) k.choose k.choose_spec.1]
      · rw [term _ _ k.choose_spec.1,if_pos (show ∃ j : Single R v, j.choose = k.choose from ⟨k,rfl⟩)]
        exact add_sub_cancel _ _
      · intro x hx nx
        rw [term _ _ hx,if_neg]
        rintro ⟨j,eq⟩
        exact nx eq.symm
    · rw [plain v ne k]
      have z : ∑ x ∈ R v, add x = 0 :=
        sum_eq_zero fun x hx ↦ by rw [term _ _ hx,if_neg (fun u ↦ k u.choose)]
      rw [z,add_zero]
  · intro x miss
    exact if_neg (fun ⟨v,hv⟩ ↦ miss v ((sees R).mp hv))

end
end Extra
