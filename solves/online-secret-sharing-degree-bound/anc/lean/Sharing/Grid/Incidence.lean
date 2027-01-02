import Sharing.Grid.Lines

/-! # A pair from two colors determines its line
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)

/-- Two distinct color levels have different residues and remain
different after doubling. This last property is needed for the leaves. -/
structure Wide (r h : ℕ) : Prop where
  many : 2 ≤ r
  room : 2*r ≤ h+1

omit [NeZero h] in
theorem Wide.lt (w : Wide r h) (i : Fin r) : 2*i.val < h := by
  have := w.room
  omega

omit [NeZero h] in
theorem Wide.distinct (w : Wide r h) {i l : Fin r} (il : i ≠ l) :
    (l.val:ZMod h) - (i.val:ZMod h) ≠ 0 ∧ (l.val:ZMod h) - (i.val:ZMod h) + ((l.val:ZMod h) - (i.val:ZMod h)) ≠ 0 := by
  have p := w.lt i
  have q := w.lt l
  have aux (s t : ℕ) (ps : s < h) (pt : t < h) (ne : s ≠ t) : (s : ZMod h) ≠ t := by
    intro u
    have v := congrArg ZMod.val u
    exact ne (by rwa [ZMod.val_natCast_of_lt ps,ZMod.val_natCast_of_lt pt] at v)
  refine ⟨sub_ne_zero.mpr (aux _ _ (by omega) (by omega) (by omega)),?_⟩
  have hi := aux _ _ q p (by omega)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hi
  intro u
  exact hi (sub_eq_zero.mp (by convert u using 1; ring))

omit [NeZero h] in
theorem offset {x a b : Address k h} {i l : Fin r} {j : Direction k}
    (left : e (i,a) ∈ line e x j) (right : e (l,b) ∈ line e x j) :
    b = a + shift j ((l.val:ZMod h) - (i.val:ZMod h)) := by
  rw [(in_line e).mp right,(in_line e).mp left,shift_sub]
  abel

omit [NeZero h] in
theorem common_line (w : Wide r h) {x y a b : Address k h} {i l : Fin r} {j t : Direction k}
    (il : i ≠ l) (p : e (i,a) ∈ line e x j) (q : e (l,b) ∈ line e x j)
    (u : e (i,a) ∈ line e y t) (v : e (l,b) ∈ line e y t) :
    j = t ∧ x = y := by
  have jt : j = t := shift_injective (w.distinct il).1
    (add_left_cancel ((offset e p q).symm.trans (offset e u v)))
  subst t
  exact ⟨rfl,add_right_cancel (((in_line e).mp p).symm.trans ((in_line e).mp u))⟩

theorem pair_unique (w : Wide r h) {g f : Edge n} (hg : g ∈ grid e) (hf : f ∈ grid e)
    {p q : Fin n} (ne : p ≠ q) (pa : p ∈ g) (qa : q ∈ g) (pb : p ∈ f) (qb : q ∈ f) :
    g = f := by
  obtain ⟨x,j,rfl⟩ := (in_grid e).mp hg
  obtain ⟨y,t,rfl⟩ := (in_grid e).mp hf
  obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective p
  obtain ⟨⟨l,b⟩,rfl⟩ := e.surjective q
  have il : i ≠ l := by
    rintro rfl
    exact ne (by rw [(in_line e).mp pa,(in_line e).mp qa])
  obtain ⟨rfl,rfl⟩ := common_line e w il pa qa pb qb
  rfl

/-- Every line has one person of each color. -/
theorem transverse {g : Edge n} (hg : g ∈ grid e) (i : Fin r) :
    ∃! a : Address k h, e (i,a) ∈ g := by
  obtain ⟨x,j,rfl⟩ := (in_grid e).mp hg
  exact ⟨_,(in_line e).mpr rfl,fun a ha ↦ (in_line e).mp ha⟩

theorem line_size {g : Edge n} (hg : g ∈ grid e) : #g = r := by
  obtain ⟨x,j,rfl⟩ := (in_grid e).mp hg
  exact size e x j

end
end Layered
