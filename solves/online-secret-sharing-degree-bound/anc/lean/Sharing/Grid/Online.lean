import Sharing.Grid.Neighbors

/-! # Even knowledge of all the lines does not identify the old people
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)

open StarPrefix OnlineSharing
variable {i l : Fin r} (b : Address k h)

theorem reaches (v : Fin n) (u : v ∈ leaves e i l b) :
    wins (grid e) (insert v (insert (e (l,b)) (fixed e i l b))) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp u
  refine ⟨_,passage e l b j,?_⟩
  intro y m
  obtain ⟨⟨c,a⟩,rfl⟩ := e.surjective y
  rw [offset e (own e l b j) m]
  by_cases eq : c = i
  · subst c
    exact mem_insert_self _ _
  apply mem_insert_of_mem
  by_cases cl : c = l
  · subst c
    simp
  exact mem_insert_of_mem (mem_image.mpr ⟨(c,j),by simp [cl,eq],rfl⟩)

theorem required (v : Fin n) (u : v ∈ leaves e i l b) :
    v ∉ (pool e i l b \ leaves e i l b) ∪ fixed e i l b := by
  intro nv
  rcases mem_union.mp nv with a|a
  · exact (mem_sdiff.mp a).2 u
  obtain ⟨j,_,rfl⟩ := mem_image.mp u
  exact fixed_avoid e b i l _ a

theorem arms (il : i ≠ l) :
    Arms (grid e) (fixed e i l b) (pool e i l b) (leaves e i l b) (e (l,b)) := by
  have eq : pool e i l b ∪ fixed e i l b = background e i l univ :=
    sdiff_union_of_subset (fixed_old e b i l)
  refine ⟨by rw [eq]; exact loses e i l _,sdiff_disjoint,by rw [eq]; simp,
    available e b il,reaches e b,?_⟩
  rintro ⟨g,hg,s⟩
  have inner : e (l,b) ∈ g := by
    obtain ⟨z,hz,_⟩ := transverse e hg l
    rcases mem_insert.mp (s hz) with h|h
    · rwa [← h]
    have sub := union_subset_union (sdiff_subset (s:=pool e i l b) (t:=leaves e i l b))
      (Subset.refl (fixed e i l b))
    have m := sub h
    rw [eq] at m
    exact False.elim (((in_background e _ _).mp m).1 rfl)
  obtain ⟨x,j,rfl⟩ := (in_grid e).mp hg
  obtain ⟨a,m,_⟩ := transverse e hg i
  have leaf : e (i,a) ∈ leaves e i l b :=
    mem_image.mpr ⟨j,mem_univ _,by rw [offset e inner m]⟩
  exact required e b _ leaf ((mem_insert.mp (s m)).resolve_left
    (fun h ↦ il (congrArg Prod.fst (e.injective h))))

/-- The lower bound grows with the size of each class. Linearity of the
shares is not assumed. Every branch is merely an order of the same grid. -/
theorem online [NeZero n] (w : Wide r h) {m : ℕ} {t : ℝ}
    (count : m + r*(k+2) ≤ (r-1)*h^(k+1) + 2)
    (ok : OnFamily (grid e) t) :
    (m:ℝ)*((k+2:ℝ)-t) ≤ pairs (k+2) * (t-1) := by
  have hr := w.many
  let i : Fin r := ⟨0,by omega⟩
  obtain ⟨l,il⟩ := other w i
  have bound := room e 0 il
  rw [Nat.sub_mul r 2 (k+2)] at bound
  have sub := Nat.mul_le_mul_right (k+2) hr
  have size : m + 2*(k+2) ≤ #(pool e i l 0)+2 := by omega
  have q := (arms e 0 il).lower (by omega) (marked e 0 w il) size ok
  simpa only [Nat.cast_add,Nat.cast_ofNat] using q

end
end Layered
