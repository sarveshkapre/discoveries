import Sharing.Grid.Regular

/-! # Moving along a line and returning on the zero direction
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)

/-- A nonempty set closed under following a group contains everybody. -/
def Connected (T : Family n) : Prop :=
  ∀ U : Edge n, U.Nonempty → (∀ g ∈ T, ∀ v ∈ g, v ∈ U → g ⊆ U) → U = univ

omit [NeZero h] in
theorem shift_add (j : Direction k) (a b : ZMod h) : shift j (a+b) = shift j a + shift j b := by
  exact sub_eq_iff_eq_add.mp (by rw [← shift_sub,add_sub_cancel_right])

theorem traverse (P : Address k h → Prop)
    (step : ∀ x, P x → ∀ j : Direction k, P (x + shift j 1))
    {x : Address k h} (u : P x) (j : Direction k) (s : ZMod h) : P (x + shift j s) := by
  rw [← ZMod.natCast_zmod_val s]
  induction s.val with
  | zero => simpa using u
  | succ m ih =>
    rw [Nat.cast_succ,shift_add,← add_assoc]
    exact step _ ih j

theorem all_directions (P : Address k h → Prop)
    (step : ∀ x, P x → ∀ j : Direction k, P (x + shift j 1))
    {x : Address k h} (u : P x) (y : Address k h) : P y := by
  let v := y-x
  let m (j : Fin k) : Address k h := shift (some (some j)) (v.1 j)
  have move (s : Finset (Fin k)) : P (x + ∑ j ∈ s, m j) := by
    induction s using Finset.induction_on with
    | empty => simpa using u
    | @insert a s ha ih =>
      rw [sum_insert ha, add_comm (m a), ← add_assoc]
      exact traverse P step ih (some (some a)) _
  have eq : (∑ j, m j) + shift (some none) v.2 = v := by
    ext l
    · simp [m,shift,Prod.fst_sum,Finset.sum_apply]
    simp [m,shift,Prod.snd_sum]
  have last := traverse P step (move univ) (some none) v.2
  rwa [add_assoc,eq,show x + v = y from add_sub_cancel _ _] at last

theorem connected (w : Wide r h) : Connected (grid e) := by
  intro U nu closed
  have two := w.many
  let lo : Fin r := ⟨0,by omega⟩
  let hi : Fin r := ⟨1,by omega⟩
  let P (x : Address k h) := e (lo,x) ∈ U
  have along (x : Address k h) (i l : Fin r) (z : e (i,x) ∈ U) : e (l,x) ∈ U := by
    have hg : line e x none ∈ grid e := (in_grid e).mpr ⟨_,_,rfl⟩
    exact closed _ hg _ (by simp [shift]) z (by simp [shift])
  have step (x) (hx : P x) (j : Direction k) : P (x + shift j 1) := by
    have hg : line e x j ∈ grid e := (in_grid e).mpr ⟨_,_,rfl⟩
    apply along _ hi lo
    exact closed _ hg (e (lo,x)) (by simp [lo]) hx (by simp [hi])
  obtain ⟨p,hp⟩ := nu
  obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective p
  apply eq_univ_of_forall
  intro v
  obtain ⟨⟨l,y⟩,rfl⟩ := e.surjective v
  exact along y lo l (all_directions P step (x:=x) (along _ i lo hp) y)

end
end Layered
