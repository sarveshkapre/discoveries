import Sharing.Middle.Variation

/-! # Reading three independent key-sized coordinates
-/
namespace Middle
open Module Hyper Finset OnlineLinear
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]
variable {n p b : ℕ} [NeZero n] {D : Scheme F n U V K} {a i j c x : Fin n} {Q : Edge n}

namespace BlockAt
variable (u : BlockAt D i x c p)
abbrev cut := u.read.comp (LinearMap.fst F V V)
abbrev residual (Q : Edge n) := Space D i x Q ⊓ LinearMap.ker u.cut

theorem erase (s : c ∈ Q) : Space D i x Q ≤ LinearMap.ker u.cut := by
  intro y hy
  obtain ⟨r,hr,rfl⟩ := member.mp hy
  change u.read (before D i r) = 0
  rw [u.same,hr c s,map_zero]

theorem all_blocks (q : peers Q i x c) : ∀ y, ∃ v ∈ Space D i x Q, u.cut v = y := by
  intro y
  obtain ⟨r,hr,z⟩ := u.full y
  exact ⟨_,member.mpr ⟨r,fun j hj ↦ z _ (q j hj).1 (q j hj).2.1 (q j hj).2.2,rfl⟩,hr⟩

theorem member_of (k : Layout i x a) (q : peers Q i x c) {r : U}
    (h : ∀ j ∈ Q, D.read (wedge i x a c) j r = 0)
    (s : before D i r = 0 ∨ before D c r = 0) :
    joint D i x r ∈ u.residual Q := by
  refine ⟨member.mpr ⟨r,fun j hj ↦ ?_,rfl⟩,?_⟩
  · rw [←earlier (i:=i) (c:=c) (q j hj).1 k.xa]
    exact h j hj
  change u.read (before D i r) = 0
  rcases s with l|l
  · rw [l,map_zero]
  rw [u.same,l,map_zero]
end BlockAt

structure Samples (Q : Edge n) (u : BlockAt D i x c p) (w : Test D i x a c) : Prop where
  ac : ∀ s, ∃ v ∈ u.residual Q, w.S v = s ∧ w.X v = s ∧ w.B v = s
  ab : ∀ s, ∃ v ∈ u.residual Q, w.S v = s ∧ w.X v = s ∧ w.B v = 0
  xc : ∀ s, ∃ v ∈ u.residual Q, w.S v = s ∧ w.X v = 0

theorem samples (t : D.Works (wedge i x a c) b) (k : Layout i x a) (m : c < x)
    (d : i ≠ c) (q : peers Q i x c) (u : BlockAt D i x c p) (w : Test D i x a c) :
    Samples Q u w := by
  obtain ⟨ac,ab,xc⟩ := loses k m d q
  constructor
  · intro s
    obtain ⟨r,er,zero⟩ := t.hide _ ac s
    simp only [forall_mem_insert,earlier m k.xa] at zero
    have l := w.left r
    have b := w.right r
    rw [zero.1,map_zero,zero_add,er] at l
    rw [zero.1,map_zero,zero_add,zero.2.1,map_zero,add_zero,er] at b
    exact ⟨_,u.member_of k q zero.2.2 (.inr zero.2.1),(w.key r).trans er,l,b⟩
  · intro s
    obtain ⟨r,er,zero⟩ := t.hide _ ab s
    simp only [forall_mem_insert,earlier k.ix k.xa] at zero
    have l := w.left r
    rw [zero.1,map_zero,zero_add,er] at l
    exact ⟨_,u.member_of k q zero.2.2 (.inl zero.2.1),(w.key r).trans er,l,w.at_b r zero.2.1⟩
  intro s
  obtain ⟨r,er,zero⟩ := t.hide _ xc s
  simp only [forall_mem_insert,earlier m k.xa,arrived k] at zero
  exact ⟨_,u.member_of k q zero.2.2 (.inr zero.2.1),(w.key r).trans er,w.at_x r zero.1⟩

end
end Middle
