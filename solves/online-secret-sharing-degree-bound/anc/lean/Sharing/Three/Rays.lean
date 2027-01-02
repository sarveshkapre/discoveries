import Sharing.Three.Twins

/-! # Plane privacy for every arrival order
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem plane_solution {z : Fin n → F} (h : Shape T) (inj : Function.Injective z)
    (two' : (2:F) ≠ 0) (no : ¬wins T I) (y : Plane F) : ∃ u r, PlanePlan T I z y u r := by
  by_cases w : Weak T
  case neg => exact regular h inj no y w
  obtain ⟨v,g,i,j,s,t,l,r,b⟩ := short_groups h w
  obtain ⟨a,c,ne⟩ := two le_rfl s
  have off : v ∈ I → i ∉ I ∧ j ∉ I := by
    intro hv
    have left' := left_missing no a hv
    have right' := left_missing no c hv
    rw [right,if_pos s] at r
    rw [show prev (first T v) = {i} from l] at left'
    rw [r] at right'
    exact ⟨by simpa using sdiff_nonempty.mp left',by simpa using sdiff_nonempty.mp right'⟩
  let d : F := if Twice T v then 2 else 1
  have cost : d = if i ∈ g ∧ j ∈ g then 2 else 1 := by simp only [d,twice_iff t w s l r]
  have q : Single T g := ⟨t.1.1,t.1.solo⟩
  obtain ⟨u,fix,sum,tw⟩ := twins two' y (sdiff_nonempty.mpr fun p ↦ no ⟨_,q.1,p⟩) b off d cost
  refine ⟨u,0,fun k m ↦ ⟨fix k m,rfl⟩,fun e m ↦ ?_⟩
  have cases := (q.all h s).subset m.1
  rw [mem_insert,mem_insert,mem_singleton] at cases
  simp only [vector,Pi.zero_apply,zero_smul,ite_self,add_zero]
  rcases cases with rfl|rfl|rfl
  · simpa only [area,if_pos (opened t.1),scale_one (opened t.1),one_smul] using sum
  · have y := advancing a
    have k : ¬Ordinary T (first T v) := fun l ↦ l (by rwa [y])
    have hv := m.2.resolve_left k
    rw [y] at hv
    rw [area,if_neg k,show prev (first T v) = {i} from l,sum_singleton,scale,y]
    exact (tw hv).1
  have y := advancing c
  have k : ¬Ordinary T (second T v) := fun l ↦ l (by rwa [y])
  have hv := m.2.resolve_left k
  rw [y] at hv
  rw [right,if_pos s] at r
  rw [area,if_neg k,r,sum_singleton,scale,y]
  exact (tw hv).2

end
end Three
