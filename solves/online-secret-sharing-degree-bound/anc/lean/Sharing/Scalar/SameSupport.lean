import Sharing.Scalar.HiddenRows

/-! # A row with no private address has only one other date

The hidden cross pairs are connected. Follow one edge, the cross edge
to the other pair and then the other edge. At each vertex the calendars
agree. If the cross edge would be a loop, the vertices already coincide.
-/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f p I : Edge n}
  {i j k v w : Fin n}

variable {x y : Cell n}

theorem synchronized (g : Valid T d) (hd : 2 ≤ d) (h : ¬Single (row T I d) e)
    (u : x ∈ row T I d e) (w : y ∈ row T I d e) : common T x.1 = common T y.1 := by
  obtain ⟨a,s,_⟩ := entry.mp u
  obtain ⟨i,hi,_,_,_,b⟩ := crossing.mp s
  obtain ⟨_,_,j,hj,_,c⟩ := crossing.mp (entry.mp w).2.1
  rw [(full g hd h u (show i ∈ x.1 by rw [b]; simp)).1,
      (full g hd h w (show j ∈ y.1 by rw [c]; simp)).1]
  by_cases ne : i = j
  · rw [ne]
  have m : cell T d e {i,j} ∈ row T I d e :=
    entry.mpr ⟨a,member hi hj ne,rfl⟩
  exact (full g hd h m (i:=i) (by simp [cell])).1.symm.trans
    (full g hd h m (i:=j) (by simp [cell])).1

theorem shared_again (g : Valid T d) (hd : 2 ≤ d) (h : ¬Single (row T I d) e)
    (u : x ∈ row T I d e) (w : y ∈ row T I d e) (m : x ∈ row T I d f) :
    y ∈ row T I d f := by
  by_cases ne : e = f
  · rwa [←ne]
  obtain ⟨r,diff,t⟩ := alternate h w
  obtain ⟨i,_,_,_,_,b⟩ := crossing.mp (entry.mp u).2.1
  obtain ⟨j,_,_,_,_,c⟩ := crossing.mp (entry.mp w).2.1
  have eq := synchronized g hd h u w
  have a := (repeat_dates g hd u m ne (show i ∈ x.1 by rw [b]; simp)).2.2
  have z := (repeat_dates g hd w t diff (show j ∈ y.1 by rw [c]; simp)).2.2
  have same (l) : index T x.1 l = index T y.1 l := by simp only [index,eq]
  have p := present m
  rw [eq] at p
  rw [same e,same f] at a
  have other : f = r := position_inj stamp _ stamp_inj p (present t)
    (show index T y.1 f = index T y.1 r by omega)
  rwa [other]

theorem rigid (g : Valid T d) (hd : 2 ≤ d) (I : Edge n) : Rigid (row T I d) := by
  intro e h x u y w
  ext f
  rw [sees,sees]
  exact ⟨shared_again g hd h u w,shared_again g hd h w u⟩

theorem same_pairs (g : Valid T d) (hd : 2 ≤ d)
    (a : ¬Single (row T I d) e) (b : ¬Single (row T I d) f)
    (u : x ∈ row T I d e) (w : x ∈ row T I d f) :
    hidden T I e = hidden T I f := by
  have eq : row T I d e = row T I d f := by
    ext y
    exact ⟨fun h ↦ shared_again g hd a u h w, fun h ↦ shared_again g hd b w h u⟩
  rw [←project (d:=d) (entry.mp u).1, eq,project (entry.mp w).1]

theorem separated (g : Valid T d) (hd : 2 ≤ d)
    (a : ¬Single (row T I d) e) (u : x ∈ row T I d e) (j : Joint T e) :
    Disjoint (left T e \ I) (right T e \ I) := by
  apply disjoint_left.mpr
  intro i hi wi
  have seen : i ∈ (hidden T I e).biUnion id := by
    rw [hidden,support ⟨_,(entry.mp u).2.1⟩]
    exact mem_union_left _ hi
  obtain ⟨p,m,r⟩ := mem_biUnion.mp seen
  have present : cell T d e p ∈ row T I d e := entry.mpr ⟨(entry.mp u).1,m,rfl⟩
  have long := (full g hd a present (i:=i) r).2
  exact (short g j (mem_sdiff.mp hi).1 (mem_sdiff.mp wi).1).ne long

end
end Extra
