import Sharing.Middle.Fork
import Sharing.Middle.Dimension

/-! # Three ways to vary the key
-/
namespace Middle
open Module Hyper Finset OnlineLinear
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]
variable {n p b : ℕ} [NeZero n] {D : Scheme F n U V K} {a i j c x : Fin n} {Q : Edge n}

/-- Three explicit tests of the claims made by an observer in the two packets.
The coordinates are S, the share of the AX decoder at X, and the share of
the ABC decoder at B. -/
structure Test (D : Scheme F n U V K) (i x a c : Fin n) where
  S : V × V →ₗ[F] K
  X : V × V →ₗ[F] K
  B : V × V →ₗ[F] K
  L : V →ₗ[F] K
  R : V →ₗ[F] K
  C : V →ₗ[F] K
  key : ∀ r, S (joint D i x r) = D.key r
  left : ∀ r, L (D.read (wedge i x a c) a r) + X (joint D i x r) = D.key r
  right : ∀ r, R (D.read (wedge i x a c) a r) + B (joint D i x r) +
      C (before D c r) = D.key r
  at_b : ∀ r, before D i r = 0 → B (joint D i x r) = 0
  at_x : ∀ r, lastPair D i x r = 0 → X (joint D i x r) = 0

theorem test (k : Layout i x a) (m : c < x) (t : D.Works (wedge i x a c) b) :
    Nonempty (Test D i x a c) := by
  obtain ⟨s,s',g,r⟩ := decode t (a:=i) (j:=i) (k:=x) (by simp [wedge,ThreeGroups.branch])
  obtain ⟨l,l',w,u⟩ := decode t (a:=a) (j:=a) (k:=x) (by simp [wedge,ThreeGroups.branch])
  obtain ⟨d,f,h,v⟩ := decode t (a:=a) (j:=i) (k:=c) (by
    simp [wedge,ThreeGroups.branch,insert_comm a i])
  simp only [earlier k.ix k.xa,earlier m k.xa,arrived k] at r u v
  refine ⟨⟨(s+s').coprod g,w.comp (LinearMap.snd F V V),f.comp (LinearMap.fst F V V),
    l+l', d,h,r,u,v,?_,?_⟩⟩
  · intro y z
    change f (before D i y) = 0
    rw [z,map_zero]
  intro y z
  change w (lastPair D i x y) = 0
  rw [z,map_zero]

def peers (Q : Edge n) (i x c : Fin n) := ∀ j ∈ Q, j < x ∧ j ≠ i ∧ j ≠ c

omit [NeZero n] in
theorem loses (k : Layout i x a) (m : c < x) (d : i ≠ c) (q : peers Q i x c) :
    ¬wins (wedge i x a c) (insert a (insert c Q)) ∧
    ¬wins (wedge i x a c) (insert a (insert i Q)) ∧
    ¬wins (wedge i x a c) (insert x (insert c Q)) := by
  have l : i ∉ Q := fun h ↦ (q i h).2.1 rfl
  have y : x ∉ Q := fun h ↦ (q x h).1.ne rfl
  have z : c ∉ Q := fun h ↦ (q c h).2.2 rfl
  have e : a ∉ Q := fun h ↦ k.xa.not_gt (q a h).1
  simp [l,y,z,e,k.ix.ne,k.ix.ne',k.xa.ne,k.xa.ne',(k.ix.trans k.xa).ne,
    (m.trans k.xa).ne,(m.trans k.xa).ne',m.ne',d,d.symm]

end
end Middle
