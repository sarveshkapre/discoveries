import Sharing.Middle.Count

/-! # Fixing one earlier participant costs two blocks of freedom
-/
namespace Middle
open Module Hyper Finset OnlineLinear
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]
variable {n p b : ℕ} [NeZero n] {D : Scheme F n U V K} {a i j c x : Fin n} {Q : Edge n}

variable [FiniteDimensional F V] [FiniteDimensional F K]

theorem cost (t : D.Works (wedge i x a c) b) (cap : b+p ≤ 2*finrank F K)
    (q : peers Q i x c) (u : BlockAt D i x c p) (w : Test D i x a c)
    (h : Samples Q u w) :
    dim (Space D i x (insert c Q)) + 2*p ≤ dim (Space D i x Q) := by
  let f := (w.S-w.X).prod (w.S-w.B)
  have sub : Space D i x (insert c Q) ≤ u.residual Q := by
    refine le_inf ?_ (u.erase (mem_insert_self _ _))
    intro v hv
    obtain ⟨r,hr,rfl⟩ := member.mp hv
    exact member.mpr ⟨r,fun j hj ↦ hr _ (mem_insert_of_mem hj),rfl⟩
  have small : (Space D i x (insert c Q)).map f ≤
      (LinearMap.range (D.read (wedge i x a c) a)).map (w.L.prod w.R) := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨r,hr,rfl⟩ := member.mp hv
    refine ⟨_,⟨r,rfl⟩,?_⟩
    change (w.L (D.read (wedge i x a c) a r),w.R (D.read (wedge i x a c) a r)) =
      (w.S (joint D i x r) - w.X (joint D i x r), w.S (joint D i x r) - w.B (joint D i x r))
    have l := w.left r
    have e := w.right r
    rw [hr _ (mem_insert_self _ _),map_zero,add_zero] at e
    rw [w.key,←l,add_sub_cancel_right,l,←e,add_sub_cancel_right]
  have sm : rankOn (Space D i x (insert c Q)) f ≤ b :=
    (Submodule.finrank_mono small).trans ((Submodule.finrank_map_le _ _).trans (t.bound a))
  have full : rankOn (u.residual Q) f = 2 * finrank F K := by
    rw [dim_onto _ _ h.two,finrank_prod,two_mul]
  have lower := restrict_image sub f (k:=p) (by omega)
  have d : dim (u.residual Q) + p = dim (Space D i x Q) :=
    deduct u.cut (u.all_blocks q)
  omega

theorem accumulate (work : Works D b) (cap : b+p ≤ 2*finrank F K)
    (k : Layout i x a) (q : peers Q i x c) :
    dim (Space D i x Q) + #Q * (2*p) ≤ dim (Space D i x ∅) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert j R hj ih =>
    have m := q _ (mem_insert_self _ _)
    have sq : peers R i x c := fun _ h ↦ q _ (mem_insert_of_mem h)
    have z : peers R i x j := fun l h ↦ ⟨(sq _ h).1,(sq _ h).2.1,ne_of_mem_of_not_mem h hj⟩
    have t := work _ (straight k m.1 m.2.1.symm)
    obtain ⟨u⟩ := block_at work cap k m.1 m.2.1.symm
    obtain ⟨w⟩ := test k m.1 t
    have step := cost t cap z u w (samples t k m.1 m.2.1.symm z u w)
    rw [card_insert_of_notMem hj,add_mul,one_mul]
    have l := ih sq
    omega

end
end Middle
