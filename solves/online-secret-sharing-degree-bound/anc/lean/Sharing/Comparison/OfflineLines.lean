import Sharing.Lines.Projection

/-! # An offline scheme with one symbol per vertex and one per incidence

Each occurrence of a given vertex uses a two-coordinate summand on the same
public slope, with the same projection. No bound on the sizes of edges is used.
-/
namespace Offline
open Hyper Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {n d : ℕ} {T : Family n} {e : Edge n} {v : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}

abbrev Tape (F : Type) (n : ℕ) := (Fin n → F) × (Edge n → Fin n → F)
abbrev Packet (F : Type) (T : Family n) (v : Fin n) := F × (↥(incident T v) → F)
def send (T : Family n) (x : Tape F n) (v : Fin n) : Packet F T v :=
  (x.1 v, fun e ↦ x.2 e v)
def total (z : Fin n → F) (x : Tape F n) (e : Edge n) : F × F :=
  (∑ i ∈ e, (x.1 i - z i * x.2 e i),∑ i ∈ e, x.2 e i)
def good (T : Family n) (z : Fin n → F) (s : F × F) (x : Tape F n) :=
  ∀ e ∈ T, total z x e = s
abbrev Space (T : Family n) (z : Fin n → F) (s : F × F) :=
  {x : Tape F n // good T z s x}

theorem total_add (z : Fin n → F) (x y : Tape F n) (e : Edge n) :
    total z (x+y) e = total z x e + total z y e := by
  apply Prod.ext
  · simp only [total,Prod.fst_add,Prod.snd_add,Pi.add_apply,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  · simp only [total,Prod.snd_add,Pi.add_apply,sum_add_distrib]

theorem reconstruction {s t : F × F} (x : Space T z s) (y : Space T z t)
    {I : Edge n} (yes : wins T I)
    (eq : ∀ i ∈ I, send T x.val i = send T y.val i) : s = t := by
  obtain ⟨e,he,sub⟩ := yes
  rw [←x.property e he,←y.property e he]
  have k (i) (hi : i ∈ e) : x.val.1 i = y.val.1 i ∧ x.val.2 e i = y.val.2 e i := by
    have h := eq i (sub hi)
    exact ⟨congrArg Prod.fst h,congrFun (congrArg Prod.snd h) ⟨e,mem_filter.mpr ⟨he,hi⟩⟩⟩
  apply Prod.ext
  · exact sum_congr rfl (fun i hi ↦ by rw [(k i hi).1,(k i hi).2])
  · exact sum_congr rfl (fun i hi ↦ (k i hi).2)

theorem lift_secret (inj : Function.Injective z) {I : Edge n} (no : ¬wins T I) (s : F × F) :
    ∃ x : Tape F n, good T z s x ∧ ∀ i ∈ I, send T x i = 0 := by
  have per (e : Edge n) : ∃ y : Fin n → F, (∀ i ∈ I, y i = 0) ∧
      (e ∈ T → (∑ i ∈ e, y i) = s.2 ∧
        (∑ i ∈ e, z i * y i) = (∑ i ∈ e, Slope.offset z I s.1 s.2 i) - s.1) := by
    by_cases he : e ∈ T
    · obtain ⟨i,hi,m⟩ := not_subset.mp (show ¬ e ⊆ I from fun h ↦ no ⟨e,he,h⟩)
      obtain ⟨y,f,h⟩ := Slope.balance inj hi m s.1 s.2
      exact ⟨y,f,fun _ ↦ h⟩
    exact ⟨0,fun _ _ ↦ rfl,fun h ↦ False.elim (he h)⟩
  choose y fixed ok using per
  refine ⟨(Slope.offset z I s.1 s.2,y),?_,?_⟩
  · intro e he
    obtain ⟨a,b⟩ := ok e he
    simp only [total,sum_sub_distrib,b,a,sub_sub_cancel,Prod.mk.eta]
  · intro i hi
    apply Prod.ext
    · simp [send,Slope.offset,hi]
    · exact funext (fun e ↦ fixed e i hi)

def transfer {s t : F × F} (u : Tape F n) (h : good T z (t-s) u) :
    Space T z s ≃ Space T z t where
  toFun x := ⟨x.val + u, fun e he ↦ by rw [total_add,x.property e he,h e he,add_sub_cancel]⟩
  invFun y := ⟨y.val - u,fun e he ↦ by
    have k := total_add z (y.val-u) u e
    rw [sub_add_cancel,y.property e he,h e he] at k
    exact add_right_cancel (k.symm.trans (add_sub_cancel _ _).symm)⟩
  left_inv x := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)

theorem privacy (inj : Function.Injective z) {I : Edge n} (no : ¬wins T I) (s t : F × F) :
    ∃ g : Space T z s ≃ Space T z t,
      ∀ r, ∀ v ∈ I, send T r.val v = send T (g r).val v := by
  obtain ⟨u,h,f⟩ := lift_secret inj no (t-s)
  refine ⟨transfer u h,?_⟩
  intro r i hi
  change send T r.val i = send T (r.val+u) i
  have k : send T (r.val+u) i = send T r.val i + send T u i := rfl
  rw [k,f i hi,add_zero]

theorem exists_tape (inj : Function.Injective z) (he : ∀ e ∈ T, e.Nonempty) (s : F × F) :
    Nonempty (Space T z s) := by
  have no : ¬wins T ∅ := by
    rintro ⟨e,h,sub⟩
    obtain ⟨i,hi⟩ := he _ h
    exact notMem_empty _ (sub hi)
  obtain ⟨u,q,_⟩ := lift_secret inj no s
  exact ⟨⟨u,q⟩⟩

end
end Offline
