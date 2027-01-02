import Sharing.Separation.Reports

/-! # What two possible new neighbors have already received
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
variable {E L R : Edge n} {c d e : Fin n} {D : Scheme F n U V K}
variable [FiniteDimensional F V] [FiniteDimensional F K]

/- Put a decoder on a three-person group, allowing repetition of a
name to handle a pair. -/
omit [FiniteDimensional F V] [FiniteDimensional F K] in
theorem decode {T : Family n} (h : D.Works T b) (m : ({a,j,k} : Edge n) ∈ T) :
    ∃ f g l : V →ₗ[F] K,
      ∀ s, f (D.read T a s) + g (D.read T j s) + l (D.read T k s) = D.key s := by
  apply three
  intro r hr hj hk
  apply h.recover _ m
  simp [hr,hj,hk]

theorem share {T : Family n} (h : D.Works T b) (bound : b+p ≤ 2*finrank F K)
    (no : ¬wins T (L ∪ R)) (l r : U →ₗ[F] K) (f g : V →ₗ[F] K)
    (left : ∀ y, l y + f (D.read T x y) = D.key y)
    (right : ∀ y, r y + g (D.read T x y) = D.key y)
    (off : ∀ y, (∀ i ∈ L ∪ R, D.read T i y = 0) → l y = 0 ∧ r y = 0) :
    ∃ π : K →ₗ[F] Block F p, Function.Surjective π ∧ ∀ y, π (l y) = π (r y) := by
  have width := (Nat.add_le_add_right (h.bound x) p).trans bound
  obtain ⟨π,hπ,z⟩ := joint (D.read T x) f g width (by
    intro s
    obtain ⟨y,e,zero⟩ := h.hide _ no s
    have q := off y zero
    exact ⟨y,by simpa only [q.1,zero_add,e] using left y,
      by simpa only [q.2,zero_add,e] using right y⟩)
  refine ⟨π,hπ,fun y ↦ ?_⟩
  have q := congrArg π ((left y).trans (right y).symm)
  rwa [map_add,map_add,z,add_left_inj] at q

theorem contact (h : D.Works (branch E x {a} {j}) b)
    (top : ∀ i, i ≤ x) (bound : b+p ≤ 2*finrank F K)
    (ha : a ∈ E) (size : #E = 3) (ax : a ≠ x) (jx : j ≠ x) :
    Nonempty (Contact (before D E x) a j p) := by
  let T := branch E x {a} {j}
  obtain ⟨f,f',q,l⟩ := decode h (a:=a) (j:=a) (k:=x) (by simp [branch,Finset.pair_comm])
  obtain ⟨g,g',q',r⟩ := decode h (a:=j) (j:=j) (k:=x) (by simp [branch,Finset.pair_comm])
  have no : ¬wins T ({a} ∪ {j}) := by
    simp [T,ax.symm,jx.symm]
    intro e
    have z := card_le_card e
    have small := card_insert_le a ({j} : Edge n)
    simp only [card_singleton] at small
    omega
  let A := (f+f').comp (D.read T a)
  let B := (g+g').comp (D.read T j)
  obtain ⟨π,hπ,eq⟩ := share h bound (x:=x) no A B q q' l r (by
    intro y hy
    have ay := hy a (by simp)
    have jy := hy j (by simp)
    simp [A,B,T,ay,jy])
  let u := π.comp (f+f')
  let v := π.comp (g+g')
  have changed (s : U) : u (before D E x a s) = v (before D E x j s) := by
    rw [←same_prefix (L:={a}) (R:={j}) top ax,←same_prefix (L:={a}) (R:={j}) top jx]
    exact eq s
  refine ⟨⟨u,v,changed,fun y ↦ ?_⟩⟩
  obtain ⟨s,rfl⟩ := hπ y
  obtain ⟨w,hw,e,k⟩ := vary (j:=j) top h ha s
  have z := k (by
    rw [wins_branch]
    simp only [singleton_subset_iff,mem_filter,mem_univ,true_and,ne_eq,not_true_eq_false,
      false_and,and_false,or_false]
    intro sub
    simpa using sub ha) ax jx
  have m := l w
  rw [z,map_zero,add_zero,e,same_prefix top ax] at m
  exact ⟨w,hw,congrArg π m⟩

end
end OnlineLinear
