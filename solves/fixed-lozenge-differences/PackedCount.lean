import FastCount

namespace OMA.Lozenge

def pointIndex (n : ℕ) (p : Point) : ℕ := (p.1*n+p.2.1)*n+p.2.2

def pointInRange (n : ℕ) (p : Point) : Prop := p.1 < n ∧ p.2.1 < n ∧ p.2.2 < n

theorem pointIndex_eq {n : ℕ} {p q : Point} (hp : pointInRange n p) (hq : pointInRange n q)
    (h : pointIndex n p = pointIndex n q) : p = q := by
  have hn : 0 < n := by have ht := hp.1; omega
  have hz := congrArg (fun a => a % n) h
  simp [pointIndex, Nat.add_mod, Nat.mod_eq_of_lt hp.2.2, Nat.mod_eq_of_lt hq.2.2] at hz
  have hxy : p.1*n+p.2.1 = q.1*n+q.2.1 := by
    unfold pointIndex at h
    rw [hz] at h
    exact Nat.mul_right_cancel hn (Nat.add_right_cancel h)
  have hy := congrArg (fun a => a % n) hxy
  simp [Nat.add_mod, Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hq.2.1] at hy
  rw [hy] at hxy
  exact Prod.ext (Nat.mul_right_cancel hn (Nat.add_right_cancel hxy)) (Prod.ext hy hz)

theorem downInRange {n : ℕ} (p : Anchor n) : pointInRange n (down (atDirection p 0)) :=
  ⟨p.val.1.isLt, p.val.2.1.isLt, p.val.2.2.isLt⟩

theorem upInRange {n : ℕ} (p : Anchor n) : pointInRange n (up (atDirection p 0)) := by
  have h := p.property
  refine ⟨?_, p.val.2.1.isLt, p.val.2.2.isLt⟩
  change p.val.1.val + 1 < n
  omega

def rawKey (p : PointKey) : Point := ((ofLex p).1, ofLex (ofLex p).2)

theorem pointKey_rawKey (p : PointKey) : pointKey (rawKey p) = p := by
  simp [pointKey, rawKey]

theorem rawKey_inRange {n : ℕ} {p : Point} (hp : pointInRange n p) :
    pointInRange n (rawKey (orbitKey p)) := by
  obtain ⟨i, hi⟩ := key_in_orbit p
  rw [hi]
  change pointInRange n (spinPoint i p)
  fin_cases i
  · exact hp
  · exact ⟨hp.2.2,hp.1,hp.2.1⟩
  · exact ⟨hp.2.1,hp.2.2,hp.1⟩

structure PackedScore where
  anchor : ℕ
  downKey : ℕ
  upKey : ℕ
  deriving DecidableEq

def packScore (n : ℕ) : Scored n → PackedScore := fun a =>
  ⟨pointIndex n (anchorPoint a.1), pointIndex n (rawKey a.2.1), pointIndex n (rawKey a.2.2)⟩

def packedScore (n : ℕ) : Anchor n ↪ PackedScore where
  toFun a := packScore n (score n a)
  inj' := by
    intro a b h
    have he := congrArg PackedScore.anchor h
    have hp := pointIndex_eq (downInRange a) (downInRange b) he
    apply Subtype.ext
    exact Prod.ext (Fin.ext (congrArg Prod.fst hp))
      (Prod.ext (Fin.ext (congrArg (fun p : Point => p.2.1) hp)) (Fin.ext (congrArg (fun p : Point => p.2.2) hp)))

def packedCompatible (a b : PackedScore) : Prop := a.downKey ≠ b.downKey ∧ a.upKey ≠ b.upKey

instance (a b : PackedScore) : Decidable (packedCompatible a b) := by
  unfold packedCompatible
  infer_instance

instance : LinearOrder PackedScore :=
  LinearOrder.lift' (fun p => pointKey (p.anchor,p.downKey,p.upKey)) (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    have ht := pointKey_injective h
    exact congrArg (fun p : Point => PackedScore.mk p.1 p.2.1 p.2.2) ht)

theorem packedCompatible_swap : Symmetric packedCompatible := by
  intro a b h
  exact ⟨h.1.symm,h.2.symm⟩

theorem packedKey {n : ℕ} (a b : Anchor n) :
    packedCompatible (packedScore n a) (packedScore n b) ↔ orbitCompatible a b := by
  rw [← compatible_key a b]
  have he (p q : Point) (hp : pointInRange n p) (hq : pointInRange n q) :
      pointIndex n (rawKey (orbitKey p)) = pointIndex n (rawKey (orbitKey q)) ↔ orbitKey p = orbitKey q := by
    constructor
    · intro h
      have ht := congrArg pointKey (pointIndex_eq (rawKey_inRange hp) (rawKey_inRange hq) h)
      simpa only [pointKey_rawKey] using ht
    · intro h
      rw [h]
  exact and_congr (not_congr (he _ _ (downInRange a) (downInRange b)))
    (not_congr (he _ _ (upInRange a) (upInRange b)))

end OMA.Lozenge
