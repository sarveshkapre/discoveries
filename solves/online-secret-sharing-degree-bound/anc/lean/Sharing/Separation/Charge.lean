import Sharing.Separation.Single

/-! # The two old packets carry three keys and a shared block
-/
namespace OnlineLinear
open Module Hyper Finset
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]
variable {n p b : ℕ} [NeZero n] {P : Fin n → U →ₗ[F] V}
  {a j k x c d : Fin n} {E : Edge n} {D : Scheme F n U V K}

omit [NeZero n] in
theorem Samples.charge [FiniteDimensional F V] [FiniteDimensional F K]
    {g h f l : V →ₗ[F] K} (t : Samples P a j d g h f l) (q : Contact P a j p)
    (aj : a ≠ j) (ad : a ≠ d) :
    3*finrank F K + p ≤ dim (moves P a j) + dim (moves P j a ⊔ moves P j d) := by
  let L := moves P a j
  let R := moves P j a ⊔ moves P j d
  let δ := q.l.coprod (-q.r)
  let first := f.comp (LinearMap.fst F V V)
  let second := l.comp (LinearMap.snd F V V)
  have zero (y : U) : δ (P a y,P j y) = 0 := by simp [δ,q.shared]
  apply le_trans _ (prod_count L R)
  apply ThreeRows.count (r:=δ) (g:=g.coprod h) (f:=first) (l:=second)
  constructor
  · intro u
    obtain ⟨y,m,s⟩ := q.varies u
    exact ⟨(P a y,0),⟨⟨y,m,rfl⟩,R.zero_mem⟩,by simp [δ,s]⟩
  · intro s
    obtain ⟨y,m,e⟩ := t.alone s
    have nil := outside m aj.symm aj.symm
    have left : P a y ∈ L := ⟨y,fun _ ia _ ↦ outside m ia ia,rfl⟩
    exact ⟨(P a y,P j y),⟨left,by rw [nil]; exact R.zero_mem⟩,zero y,by simp [nil,e],
      by simp [second,nil]⟩
  · intro s
    obtain ⟨y,m,w,e,o⟩ := t.both s
    have right : P j y ∈ R := Submodule.mem_sup_left ⟨y,turn m,rfl⟩
    exact ⟨(P a y,P j y),⟨⟨y,m,rfl⟩,right⟩,zero y,w,e,o⟩
  intro s
  obtain ⟨y,m,w,e⟩ := t.other s
  have nil := outside m aj ad
  have right : P j y ∈ R := Submodule.mem_sup_right ⟨y,m,rfl⟩
  exact ⟨(P a y,P j y),⟨by rw [nil]; exact L.zero_mem,right⟩,zero y,by simp [nil,w],
    by simp [first,nil],e⟩

end
end OnlineLinear
