import QuintReject

/-! Relate a compressed table to the actual sequence. A ledger records only
steps already taken. A true statement about a later row cannot license an
earlier rejection. -/
namespace SignedGreedy.Quint

def Old (m : ℤ) (a : ℕ → ℤ) (n : ℕ) (z : ℤ) := ∃ i < n, (rule m).old a i=z+1

namespace Table

structure Entry (T : Table) (a : ℕ → ℤ) (k : ℕ) (X : ℤ) (F : ℤ → Prop) : Prop where
  start : Frame T.m a k X (X+1) (X+2) (X+3) F
  seen : ∀ z, 3 < z → z ≤ T.last → (F (X+z) ↔ z=T.extra)
  safe : ∀ z, z < 0 → (T.floor ≤ z ∨ z = T.exception) → ¬ Hit a (X+z)

def Ledger (T : Table) (a : ℕ → ℤ) (k n : ℕ) (X : ℤ) :=
  ∀ i, k ≤ i → i < n →
    T.marked ((rule T.m).old a i-1-X) ∧ T.picked (a (i+4)-1-X)

/-- The four values just before making the choice at y. -/
def Window (T : Table) (s : Row) (a : ℕ → ℤ) (n : ℕ) (X y : ℤ) :=
  Frame T.m a n (X+y-s.g-s.h-s.j) (X+y-s.g-s.h) (X+y-s.g) (X+y) (Old T.m a n)

structure Step (T : Table) (a : ℕ → ℤ) (k : ℕ) (X : ℤ) (s : Row) (y : ℤ) (n : ℕ) : Prop where
  index : k ≤ n
  ledger : T.Ledger a k (n+1) X
  issued : (rule T.m).old a n=X+(y+s.offset)+1
  after : Frame T.m a (n+1) (X+y-s.g-s.h) (X+y-s.g) (X+y) (X+(y+s.d)) (Old T.m a (n+1))

def Done (T : Table) (a : ℕ → ℤ) (k : ℕ) (X : ℤ) (b : ℤ) :=
  ∀ r ∈ T.rows, ∀ w, r.centers.Has w → w < b → ∃ n, T.Step a k X r w n

variable {T : Table} {s : Row} {y z X : ℤ} {k n : ℕ}
  {F : ℤ → Prop} {a : ℕ → ℤ}

theorem prefix_pick (g : Greedy (rule T.m) a) (e : T.Entry a k X F)
    (ld : T.Ledger a k n X) {j : ℕ} (hj : j ≤ n+3)
    (lo : 0 ≤ z) (eq : a j=X+z+1) : T.picked z := by
  by_cases h : j≤k+3
  · have := g.mono.monotone h
    rw [e.start.h3] at this
    exact T.init_pick lo (by omega)
  · have q := (ld (j-4) (by omega) (by omega)).2
    rw [show j-4+4=j by omega,eq, show X+z+1-1-X=z by omega] at q
    exact q

theorem safe_value (g : Greedy (rule T.m) a) (ok : T.check) (e : T.Entry a k X F)
    (ld : T.Ledger a k n X) (w : Window T s a n X y)
    (hs : s ∈ T.rows) (yc : s.centers.Has y) :
    X+y < X+(y+s.offset) ∨ ¬ Hit a (X+(y+s.offset)) := by
  by_cases h : y < y+s.offset
  · exact .inl (by omega)
  right
  by_cases l : y+s.offset<0
  · exact e.safe _ l (bottom (row ok hs) yc)
  rintro ⟨j,hj⟩
  have le : j ≤ n+3 := g.mono.le_iff_le.mp (by rw [hj,w.h3];omega)
  exact exclusion ok (issue hs yc) (prefix_pick g e ld le (by omega) hj)

theorem available (ok : T.check) (e : T.Entry a k X F) (ld : T.Ledger a k n X)
    (hs : s ∈ T.rows) (yc : s.centers.Has y) : ¬ Old T.m a n (X+(y+s.d)) := by
  rintro ⟨i,hi,he⟩
  by_cases b : i < k
  · have v := row ok hs
    have := v.lo
    have := v.last
    have := v.d
    have := Row.center yc
    have hit := (e.start.ahead (X+(y+s.d)) (by omega)).mp ⟨i,b,he⟩
    have eq := (e.seen (y+s.d) (by omega) (by omega)).mp hit
    exact Span.apart v.extra (Row.endpoint yc) (Span.point_hit.mpr eq)
  · have issued := (ld i (by omega) hi).1
    rw [he,show X+(y+s.d)+1-1-X=y+s.d by omega] at issued
    exact exclusion ok issued (pick hs yc)

theorem taken (ok : T.check) (e : T.Entry a k X F) (done : T.Done a k X y)
    (hz : T.picked z) (le : z≤y) : Hit a (X+z) := by
  rcases pick_from hz with ⟨l,h⟩|⟨r,hr,w,c,rfl⟩
  · have u := e.start
    rcases (show z=0 ∨ z=1 ∨ z=2 ∨ z=3 by omega) with h|h|h|h
    · exact ⟨k,by rw [u.h0];omega⟩
    · exact ⟨k+1,by rw [u.h1];omega⟩
    · exact ⟨k+2,by rw [u.h2];omega⟩
    · exact ⟨k+3,by rw [u.h3];omega⟩
  · have := (row ok hr).d
    obtain ⟨i,hi⟩ := done r hr w c (by omega)
    exact ⟨i+4,hi.after.h3⟩

theorem blocked_actual (g : Greedy (rule T.m) a) (ok : T.check) (e : T.Entry a k X F)
    (done : T.Done a k X y) (w : Window T s a n X y) (kn : k ≤ n)
    (v : ValidRow T s) (yc : s.centers.Has y)
    (z : ℤ) (l : X+y < z) (h : z < X+(y+s.d)) :
    Old T.m a n z ∨ dot T.m (X+y-s.g-s.h-s.j) (X+y-s.g-s.h) (X+y-s.g) (X+y) z=z ∨
      (dot T.m (X+y-s.g-s.h-s.j) (X+y-s.g-s.h) (X+y-s.g) (X+y) z ≤ X+y ∧
       Hit a (dot T.m (X+y-s.g-s.h-s.j) (X+y-s.g-s.h) (X+y-s.g) (X+y) z)) := by
  let i := z-(X+y)
  have zi : z=X+y+i := by dsimp [i];omega
  rw [zi,Row.project _ _ v.base]
  rcases rejects (i:=i) v yc (by omega) (by omega) with eq|⟨le,u⟩|ex|⟨r,hr,b,hb,t,off⟩
  · exact .inr (.inl (by omega))
  · right;right
    rw [add_assoc X y]
    exact ⟨by omega,taken ok e done u (by omega)⟩
  · have := Row.center yc
    have := v.lo
    have := v.last
    have f := (e.seen (y+i) (by omega) (by omega)).mpr ex
    obtain ⟨j,hj,hj'⟩ := (e.start.ahead _ (by omega)).mpr f
    exact .inl ⟨j,by omega,by omega⟩
  · have := (row ok hr).d
    obtain ⟨j,a'⟩ := done r hr b hb (by omega)
    have le : j+4≤n+3 := g.mono.le_iff_le.mp (by
      have hh : a (j+4) = X+(b+r.d)+1 := a'.after.h3
      rw [hh,w.h3];omega)
    exact .inl ⟨j,by omega,by rw [a'.issued];omega⟩

end Table
end SignedGreedy.Quint
