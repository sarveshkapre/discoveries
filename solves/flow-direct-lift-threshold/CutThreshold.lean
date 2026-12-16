import CutCharge

namespace DirectLift

/-- One positive-increment cut and a second cut with reversed cycle.
The list lengths in each pair add to at most the size of its class. -/
structure Failure (k c t s h : ℤ) where
  ix : List ℤ
  ox : List ℤ
  il : List ℤ
  ol : List ℤ
  ii : List ℤ
  oo : List ℤ
  hx : ∀ r ∈ ix, k-c < r
  hy : ∀ r ∈ ox, r < k
  hz : ∀ r ∈ il, 0 < r
  hw : ∀ r ∈ ol, r < k-c
  hi : ∀ r ∈ ii, 0 < r
  ho : ∀ r ∈ oo, r < k
  balanced : ix.length + il.length = ox.length + ol.length
  full : t ≤ (ix.length:ℤ) + ox.length + il.length + ol.length + ii.length + oo.length
  rest : s ≤ (ii.length:ℤ) + oo.length
  violation : k ≤ fee k ix ox il ol ii oo
  used : (ix.length:ℤ) + ox.length ≤ h

lemma Failure.bound {k c t s h : ℤ} (q : Failure k c t s h) (hc : 3 ≤ c) :
    2 * count k c t s ≤ h :=
  (cut_bound k c t s hc q.ix q.ox q.il q.ol q.ii q.oo q.hx q.hy q.hz q.hw
    q.hi q.ho q.balanced q.full q.rest q.violation).trans q.used

def threshold (k c t s : ℤ) : ℤ :=
  2 * count k c t s + 2 * count k (k-c) t s

theorem threshold_le (k c t s h l : ℤ) (hc : 3 ≤ c) (hr : 3 ≤ k-c)
    (p : Failure k c t s h) (n : Failure k (k-c) t s l) :
    threshold k c t s ≤ h+l :=
  add_le_add (p.bound hc) (n.bound hr)

/-- Number of extra edges leaving one block in the saturated construction. -/
def exits (k c t s : ℤ) : ℤ := (c-2) * count k c t s - k

theorem size_conditions (k c t s : ℤ) (hs : 0 ≤ s) (hc : 3 ≤ c) (hr : 3 ≤ k-c) :
    2 ≤ count k c t s ∧ s ≤ exits k c t s ∧
      t ≤ 2 * count k c t s + exits k c t s ∧
      (c-2) * count k c t s = k + exits k c t s := by
  have ⟨u,v⟩ := (count_le k c t s _ hc).mp (le_refl (count k c t s))
  have h : 2 ≤ count k c t s := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show count k c t s ≤ 1 by omega)
      (show 0 ≤ c-2 by omega)
    omega
  unfold exits
  rw [sub_mul] at u ⊢
  omega

example : threshold 7 3 0 0 = 22 := by decide
example : threshold 7 3 20 0 = 32 := by decide
example : threshold 7 3 20 5 = 38 := by decide

#print axioms threshold_le
#print axioms size_conditions
end DirectLift
