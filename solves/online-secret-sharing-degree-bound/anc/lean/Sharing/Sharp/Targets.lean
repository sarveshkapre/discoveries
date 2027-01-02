import Sharing.Sharp.Plane

/-! # Projecting contributions and testing dependencies

The three kinds of variables are hidden primary vectors, private scalar
reserves, and pads interior to one side of a final completion.
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable {z : Fin n → F}

def hidden (T : Family n) (I e : Edge n) := points T e \ I
def spenders (T : Family n) (I e : Edge n) :=
  (hidden T I e).filter fun i ↦ Uses T i e
def inside (T : Family n) (I e : Edge n) :=
  (internal T e).filter fun p ↦ ∀ i ∈ p, i ∉ I

abbrev Changes (F : Type) (n : ℕ) :=
  (Fin n → Plane F) × (Fin n → F) × (Edge n → F)

def total (z : Fin n → F) (T : Family n) (I e : Edge n) (x : Changes F n) : Plane F :=
  (∑ i ∈ hidden T I e, x.1 i) + (∑ i ∈ spenders T I e, x.2.1 i • ray (z i)) +
    ∑ p ∈ inside T I e, x.2.2 p • up F

def system (z : Fin n → F) (T : Family n) (I : Edge n) :
    Changes F n →ₗ[F] (Edge n → Plane F) where
  toFun x e := observe T I e F (total z T I e x)
  map_add' x y := by
    funext e
    simp only [total,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,sum_add_distrib,map_add]
    abel
  map_smul' c x := by
    funext e
    simp only [total,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_assoc,RingHom.id_apply]
    rw [←map_smul,smul_add,smul_add,smul_sum,smul_sum,smul_sum]

abbrev Weight (F : Type) [Field F] (n : ℕ) := Edge n → Plane F →ₗ[F] F

structure Relation (z : Fin n → F) (T : Family n) (I : Edge n) (w : Weight F n) : Prop where
  active : ∀ e, w e ≠ 0 → Active T I e
  blind : ∀ e, Thin T (last e) → w e (ray (slope T e F)) = 0
  vanishes : ∀ x, ∑ e, w e (total z T I e x) = 0

theorem solve (β : Plane F)
    (single : ∀ w : Weight F n, Relation z T I w → ∀ e, w e ≠ 0 →
      ∃ i, hidden T I e = {i}) :
    ∃ x : Changes F n, ∀ e, observe T I e F (total z T I e x) = observe T I e F β := by
  let y (e : Edge n) := observe T I e F β
  suffices h : y ∈ LinearMap.range (system z T I) by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,fun e ↦ congrFun hx e⟩
  by_contra outside
  obtain ⟨f,ne,ann⟩ := Submodule.exists_le_ker_of_notMem outside
  let w : Weight F n := fun e ↦
    (f.comp (LinearMap.single F (fun _ : Edge n ↦ Plane F) e)).comp (observe T I e F)
  have apply (v : Edge n → Plane F) :
      f (fun e ↦ observe T I e F (v e)) = ∑ e, w e (v e) := by
    have eq : (fun e ↦ observe T I e F (v e)) = ∑ e, Pi.single e (observe T I e F (v e)) := by
      funext e
      rw [Finset.sum_apply]
      exact (Fintype.sum_pi_single e (fun e ↦ observe T I e F (v e))).symm
    rw [eq,map_sum]
    rfl
  have rel : Relation z T I w := by
    constructor
    · intro e nz
      by_contra h
      exact nz (by simp [w,observe,h])
    · intro e he
      by_cases b : Active T I e <;> simp [w,observe,b,he]
    · intro x
      rw [←apply (fun e ↦ total z T I e x)]
      exact ann (LinearMap.mem_range_self (system z T I) x)
  apply ne
  let x : Changes F n := (fun _ ↦ β,0,0)
  unfold y
  rw [apply (fun _ ↦ β),←rel.vanishes x]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases a : w e = 0
  · simp [a]
  obtain ⟨i,hi⟩ := single w rel e a
  simp [total,hi,x]

end
end Incidence
