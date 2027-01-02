import Sharing.Grid.Regular

/-! # Looking at two colors

Condition on all participants outside the two colors. Adding a right
vertex then wins exactly when one of its left neighbors is present.
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)

/-- Give all other colors to the observing team, together with a
specified set of addresses in the left color. -/
def background (i l : Fin r) (A : Finset (Address k h)) : Edge n :=
  univ.filter fun v ↦ (e.symm v).1 ≠ l ∧ ((e.symm v).1 = i → (e.symm v).2 ∈ A)

variable {i l : Fin r} {a b : Address k h} {A B : Finset (Address k h)}

omit [NeZero h] in
@[simp] theorem in_background (c : Fin r) (y : Address k h) :
    e (c,y) ∈ background e i l A ↔ c ≠ l ∧ (c = i → y ∈ A) := by
  simp [background]

omit [NeZero h] in
theorem left (il : i ≠ l) : e (i,a) ∈ background e i l A ↔ a ∈ A := by
  simp [il]

omit [NeZero h] in
theorem grow (sub : A ⊆ B) : background e i l A ⊆ background e i l B := by
  intro v m
  obtain ⟨⟨c,y⟩,rfl⟩ := e.surjective v
  rw [in_background] at *
  exact ⟨m.1,fun q ↦ sub (m.2 q)⟩

theorem loses (i l : Fin r) (A : Finset (Address k h)) :
    ¬wins (grid e) (background e i l A) := by
  rintro ⟨g,hg,w⟩
  obtain ⟨x,m,_⟩ := transverse e hg l
  exact ((in_background e l x).mp (w m)).1 rfl

/-- A line has been completed iff the two specified colors meet on it. -/
theorem paired (il : i ≠ l) (b : Address k h) (A : Finset (Address k h)) :
    wins (grid e) (insert (e (l,b)) (background e i l A)) ↔
    ∃ j : Direction k, b - shift j ((l.val:ZMod h) - (i.val:ZMod h)) ∈ A := by
  constructor
  · rintro ⟨g,hg,s⟩
    obtain ⟨x,j,rfl⟩ := (in_grid e).mp hg
    obtain ⟨z,m,_⟩ := transverse e hg l
    have a : e (l,z) = e (l,b) :=
      (mem_insert.mp (s m)).resolve_right fun v ↦ ((in_background e l z).mp v).1 rfl
    have eq := congrArg Prod.snd (e.injective a)
    change z = b at eq
    subst z
    obtain ⟨u,k,_⟩ := transverse e hg i
    have p := (mem_insert.mp (s k)).resolve_left (fun y ↦ il (congrArg Prod.fst (e.injective y)))
    exact ⟨j,by rw [offset e k m,add_sub_cancel_right]; exact (left e il).mp p⟩
  rintro ⟨j,hj⟩
  let v := b - shift j ((l.val:ZMod h) - (i.val:ZMod h))
  refine ⟨ray e i v j,passage e i v j,?_⟩
  intro p hp
  obtain ⟨⟨c,y⟩,rfl⟩ := e.surjective p
  have eq := offset e (own e i v j) hp
  by_cases cl : c = l
  · subst c
    exact mem_insert.mpr (.inl (by rw [eq]; simp [v]))
  apply mem_insert_of_mem
  rw [in_background]
  refine ⟨cl,?_⟩
  rintro rfl
  simpa [eq,v] using hj

theorem together (il : i ≠ l) (b : Address k h) (A : Finset (Address k h))
    (j : Direction k) :
    wins (grid e) (insert (e (i,b - shift j ((l.val:ZMod h) - (i.val:ZMod h))))
      (insert (e (l,b)) (background e i l A))) := by
  rw [insert_comm]
  obtain ⟨g,hg,sub⟩ := (paired e il b (insert (b - shift j ((l.val:ZMod h) - (i.val:ZMod h))) A)).mpr
    ⟨j,mem_insert_self _ _⟩
  refine ⟨g,hg,sub.trans (insert_subset_insert _ ?_)⟩
  intro x hx
  obtain ⟨⟨c,y⟩,rfl⟩ := e.surjective x
  rw [in_background] at hx
  rw [mem_insert,in_background]
  by_cases eq : c = i
  · subst c
    rcases mem_insert.mp (hx.2 rfl) with h|h
    · exact .inl (by rw [h])
    exact .inr ⟨hx.1,fun _ ↦ h⟩
  exact .inr ⟨hx.1,fun p ↦ (eq p).elim⟩

end
end Layered
