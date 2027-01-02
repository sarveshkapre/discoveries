import Sharing.Middle.Toll

/-! # A lower bound for a single family with four nonisolated participants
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

theorem combine (work : Works D b) (cap : b+p ≤ 2*finrank F K)
    (k : Layout i x a) (m : c < x) (d : i ≠ c) (q : peers Q i x c) :
    (2*#Q+3)*p ≤ finrank F K := by
  have t := work _ (straight k m d)
  obtain ⟨u⟩ := block_at work cap k m d
  obtain ⟨w⟩ := test k m t
  have base := (samples t k m d q u w).minimum q
  have upper := accumulate work cap k q
  have z : dim (Space D i x ∅) ≤ 2*b := by
    have sub : Space D i x ∅ ≤ LinearMap.range (joint D i x) := by
      intro y hy
      obtain ⟨r,_,rfl⟩ := member.mp hy
      exact ⟨r,rfl⟩
    refine (Submodule.finrank_mono sub).trans ((pairs _ _).trans ?_)
    have e := t.bound i
    have f := t.bound x
    rw [earlier k.ix k.xa] at e
    rw [arrived k] at f
    rw [two_mul]
    exact Nat.add_le_add e f
  rw [add_mul,mul_assoc,mul_left_comm]
  omega

/-- One fixed family, in every order. The key length is not prescribed. -/
theorem linear_limit (hn : 4 ≤ n) (work : Works D b) (cap : b+p ≤ 2*finrank F K) :
    (2*n-5)*p ≤ finrank F K := by
  let x : Fin n := ⟨n-2,by omega⟩
  let a : Fin n := ⟨n-1,by omega⟩
  let i : Fin n := ⟨n-3,by omega⟩
  let c : Fin n := ⟨n-4,by omega⟩
  have k : Layout i x a := by
    constructor
    · change n-3 < n-2; omega
    · change n-2 < n-1; omega
    · intro j; change j.val ≤ n-1; omega
    intro j h
    have neq : j.val ≠ n-1 := fun u ↦ h (Fin.ext u)
    change j.val ≤ n-2; omega
  have ci : c < i := by change n-4 < n-3; omega
  have q : peers (Iio c) i x c := by
    intro j hj
    have lt := mem_Iio.mp hj
    exact ⟨lt.trans (ci.trans k.ix),(lt.trans ci).ne,lt.ne⟩
  have e := combine work cap k (ci.trans k.ix) ci.ne' q
  rw [Fin.card_Iio,show c.val = n-4 from rfl,show 2*(n-4)+3 = 2*n-5 by omega] at e
  exact e

end
end Middle
