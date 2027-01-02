import Sharing.Middle.Orders

/-! # An earlier pair must already hold a common block
-/
namespace Middle
open Module Hyper Finset OnlineLinear
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]
variable {n p b : ℕ} [NeZero n] {D : Scheme F n U V K} {a i j c x : Fin n} {Q : Edge n}

def Works (D : Scheme F n U V K) (b : ℕ) := ∀ T, Pattern T → D.Works T b

omit [NeZero n] in
theorem straight (k : Layout i x a) (m : c < x) (d : i ≠ c) :
    Pattern (wedge i x a c) :=
  ⟨i,x,a,c,k.ix.ne,(k.ix.trans k.xa).ne,d,k.xa.ne,m.ne',(m.trans k.xa).ne',rfl⟩

omit [NeZero n] in
theorem fork (k : Layout i x a) (m : c < x) (d : i ≠ c) : Pattern (wedge i x c a) :=
  ⟨i,x,c,a,k.ix.ne,d,(k.ix.trans k.xa).ne,m.ne',k.xa.ne,(m.trans k.xa).ne,rfl⟩

theorem old_fork (l : j < x) (v : x < a) :
    D.read (wedge i x c a) j = before D j := by
  have m : past (wedge i x c a) j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨q,r⟩ := in_past.mp he
    simp only [wedge,ThreeGroups.branch,mem_insert,mem_singleton] at q
    rcases q with rfl|rfl|rfl
    · exact (l.trans v).not_ge ((le_last (by simp : a ∈ ({i,c,a} : Edge n))).trans r)
    · exact l.not_ge ((le_last (by simp : x ∈ ({i,x} : Edge n))).trans r)
    exact l.not_ge ((le_last (by simp : x ∈ ({c,x} : Edge n))).trans r)
  simp only [before,Scheme.read,report,m]
  simp [past]

/-- Changing B while all other earlier people except C are fixed can vary
a block of p coordinates readable from either packet. -/
structure BlockAt (D : Scheme F n U V K) (i x c : Fin n) (p : ℕ) where
  read : V →ₗ[F] Block F p
  peer : V →ₗ[F] Block F p
  same : ∀ r, read (before D i r) = peer (before D c r)
  full : ∀ y, ∃ r, read (before D i r) = y ∧
    ∀ j, j < x → j ≠ i → j ≠ c → before D j r = 0

variable [FiniteDimensional F V] [FiniteDimensional F K]

theorem block_at (work : Works D b) (cap : b+p ≤ 2*finrank F K)
    (k : Layout i x a) (m : c < x) (d : i ≠ c) : Nonempty (BlockAt D i x c p) := by
  let T := wedge i x c a
  have t : D.Works T b := work _ (fork k m d)
  obtain ⟨f,f',g,l⟩ := decode t (a:=i) (j:=i) (k:=x) (by simp [T,wedge,ThreeGroups.branch])
  obtain ⟨u,u',w,r⟩ := decode t (a:=c) (j:=c) (k:=x) (by simp [T,wedge,ThreeGroups.branch])
  have e := (k.ix.trans k.xa).ne
  have q := (m.trans k.xa).ne
  have no : ¬wins T ({i} ∪ {c}) := by
    simp [T,e.symm,q.symm,m.ne',k.ix.ne']
  obtain ⟨π,onto,z⟩ := share t cap no
    ((f+f').comp (D.read T i)) ((u+u').comp (D.read T c)) g w l r (by
      intro v h
      simp [h _ (show i ∈ ({i} ∪ {c} : Edge n) by simp),
        h _ (show c ∈ ({i} ∪ {c} : Edge n) by simp)])
  refine ⟨⟨π.comp (f+f'),π.comp (u+u'),?_,?_⟩⟩
  · intro v
    rw [←old_fork (i:=i) (c:=c) k.ix k.xa,←old_fork (i:=i) (c:=c) m k.xa]
    exact z v
  intro y
  obtain ⟨s,rfl⟩ := onto y
  let I := univ.filter fun j ↦ j ≠ i ∧ j ≠ c
  obtain ⟨v,ev,zero⟩ := t.hide I (by simp [T,I]) s
  have ox := zero x (by simp [I,k.ix.ne',m.ne'])
  have a1 := l v
  rw [ox,map_zero,add_zero,ev] at a1
  refine ⟨v,?_,fun j hj ji jc ↦ ?_⟩
  · rw [←old_fork (i:=i) (c:=c) k.ix k.xa]
    exact congrArg π a1
  rw [←old_fork (i:=i) (c:=c) hj k.xa]
  exact zero _ (by simp [I,ji,jc])

end
end Middle
