import Sharing.Separation.Prefix
import Sharing.Middle.Dimension

/-! # Three key changes and a shared block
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

/-- Think of one row as changing the old word on A alone, the next
on A and B, and the last on B and D. In the two latter rows the
newcomer's packet is fixed. Each row can change the key arbitrarily. -/
structure ThreeRows (L : Submodule F V) (r : V →ₗ[F] Block F p)
    (g f l : V →ₗ[F] K) : Prop where
  common : ∀ t, ∃ u ∈ L, r u = t
  alone : ∀ s, ∃ u ∈ L, r u = 0 ∧ g u = s ∧ l u = 0
  both : ∀ s, ∃ u ∈ L, r u = 0 ∧ g u = s ∧ f u = s ∧ l u = s
  other : ∀ s, ∃ u ∈ L, r u = 0 ∧ g u = s ∧ f u = 0 ∧ l u = s

variable {L : Submodule F V} {r : V →ₗ[F] Block F p} {g f l : V →ₗ[F] K}

/- After setting the shared difference to zero, the three key-sized
columns g−l, f and l can be set successively. -/
omit [NeZero n] in
theorem ThreeRows.count [FiniteDimensional F V] [FiniteDimensional F K]
    (t : ThreeRows L r g f l) : 3*finrank F K + p ≤ dim L := by
  let M := L ⊓ LinearMap.ker r
  have first : ∀ s, ∃ u ∈ M, (g-l) u = s := by
    intro s
    obtain ⟨u,m,z,k,b⟩ := t.alone s
    exact ⟨u,⟨m,z⟩,by rw [LinearMap.sub_apply,k,b,sub_zero]⟩
  have two : ∀ s, ∃ u ∈ M ⊓ LinearMap.ker (g-l), (f.prod l) u = s := by
    apply Middle.layers
    · intro s
      obtain ⟨u,m,z,k,b,o⟩ := t.both s
      exact ⟨u,⟨⟨m,z⟩,by change (g-l) u = 0; rw [LinearMap.sub_apply,k,o,sub_self]⟩,b⟩
    intro s
    obtain ⟨u,m,z,k,b,o⟩ := t.other s
    exact ⟨u,⟨⟨m,z⟩,by change (g-l) u = 0; rw [LinearMap.sub_apply,k,o,sub_self]⟩,b,o⟩
  have m := dim_onto M ((g-l).prod (f.prod l)) (Middle.layers _ _ _ first (by
    intro s
    obtain ⟨u,⟨h,z⟩,e⟩ := two s
    exact ⟨u,h,z,e⟩))
  rw [finrank_prod,finrank_prod] at m
  have q := Middle.deduct r t.common
  rw [←q, show 3*finrank F K = finrank F K + (finrank F K + finrank F K) by omega, ←m]
  exact Nat.add_le_add_right (Submodule.finrank_map_le _ M) _

omit [NeZero n] in
theorem prod_count [FiniteDimensional F V] (L R : Submodule F V) :
    dim (L.prod R) ≤ dim L + dim R := by
  let t := L.subtype.prodMap R.subtype
  have h : L.prod R ≤ LinearMap.range t := by
    rintro ⟨a,b⟩ ⟨x,y⟩
    exact ⟨(⟨a,x⟩,⟨b,y⟩),rfl⟩
  exact (Submodule.finrank_mono h).trans (t.finrank_range_le.trans_eq finrank_prod)

end
end OnlineLinear
