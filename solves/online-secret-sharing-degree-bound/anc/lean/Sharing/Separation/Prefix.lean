import Sharing.Linear.Projection
import Sharing.Linear.Policy

/-! # Variations supported on two old people

An apparent isolate could later be a second neighbor. Each possible
partner therefore occupies an independent block in the packet.
-/
namespace OnlineLinear
open Module
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]
  [AddCommGroup K] [Module F K]
open Hyper Finset
variable {n p b : ℕ} [NeZero n] {P : Fin n → U →ₗ[F] V}
  {a j k x : Fin n}

def onTwo (P : Fin n → U →ₗ[F] V) (a j : Fin n) : Submodule F U where
  carrier := {r | ∀ i, i ≠ a → i ≠ j → P i r = 0}
  add_mem' := by
    intro r s hr hs i ia ij
    rw [map_add,hr i ia ij,hs i ia ij,zero_add]
  zero_mem' := by intros i _ _; exact map_zero _
  smul_mem' := by
    intro c r hr i ia ij
    rw [map_smul,hr i ia ij,smul_zero]

omit [NeZero n] in
theorem outside {r : U} (h : r ∈ onTwo P a j) {i : Fin n} (ia : i ≠ a) (ij : i ≠ j) :
    P i r = 0 := h i ia ij

omit [NeZero n] in
theorem turn {r : U} (h : r ∈ onTwo P a j) : r ∈ onTwo P j a :=
  fun _ ij ia ↦ outside h ia ij

def moves (P : Fin n → U →ₗ[F] V) (a j : Fin n) := (onTwo P a j).map (P a)

structure Contact (P : Fin n → U →ₗ[F] V) (a j : Fin n) (p : ℕ) where
  l : V →ₗ[F] Block F p
  r : V →ₗ[F] Block F p
  shared : ∀ s, l (P a s) = r (P j s)
  varies : ∀ y, ∃ s ∈ onTwo P a j, l (P a s) = y

namespace Contact

omit [NeZero n] in
theorem silent (c : Contact P a j p) (ja : j ≠ a) (jk : j ≠ k) :
    moves P a k ≤ LinearMap.ker c.l := by
  rintro _ ⟨s,h,rfl⟩
  rw [LinearMap.mem_ker,c.shared,outside h ja jk,map_zero]

omit [NeZero n] in
theorem free [FiniteDimensional F V] (c : Contact P a j p) (L : Submodule F V)
    (z : L ≤ LinearMap.ker c.l) : dim L + p ≤ dim (L ⊔ moves P a j) := by
  have full : rankOn (L ⊔ moves P a j) c.l = p := by
    refine (dim_onto _ _ ?_).trans (block_dim _)
    intro y
    obtain ⟨s,hs,e⟩ := c.varies y
    exact ⟨P a s,Submodule.mem_sup_right ⟨s,hs,rfl⟩,e⟩
  have add := split_dim (L ⊔ moves P a j) c.l
  rw [full,add_comm] at add
  exact (Nat.add_le_add_right (Submodule.finrank_mono (le_inf le_sup_left z)) _).trans_eq add

end Contact

omit [NeZero n] in
theorem room [FiniteDimensional F V] (L : Submodule F V) (S : Edge n)
    (inside : L ≤ LinearMap.range (P a)) (ha : a ∉ S)
    (supply : ∀ i ∈ S, ∃ c : Contact P a i p, L ≤ LinearMap.ker c.l) :
    dim L + #S * p ≤ dim (LinearMap.range (P a)) := by
  induction S using Finset.induction_on generalizing L with
  | empty => simpa using Submodule.finrank_mono inside
  | @insert j T hj ih =>
    obtain ⟨c,hc⟩ := supply j (mem_insert_self j T)
    have add := c.free L hc
    have ia : a ∉ T := fun h ↦ ha (mem_insert_of_mem h)
    have in' : L ⊔ moves P a j ≤ LinearMap.range (P a) :=
      sup_le inside (fun _ ⟨s,_,e⟩ ↦ ⟨s,e⟩)
    have more := ih _ in' ia (by
      intro i hi
      obtain ⟨d,hd⟩ := supply i (mem_insert_of_mem hi)
      exact ⟨d,sup_le hd (d.silent (ne_of_mem_of_not_mem hi ia) (ne_of_mem_of_not_mem hi hj))⟩)
    rw [card_insert_of_notMem hj,Nat.add_mul,one_mul]
    omega

end
end OnlineLinear
