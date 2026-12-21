import Core
open Finset
namespace Panurge.Scene
variable {r u v : ℕ} (S : Scene r u v) {R B P X : Pt} {p : ℕ}

noncomputable def ex (R X : Pt) := R.filter fun y => ¬ S.halo {y} (S.U \ R) ⊆ X
noncomputable def side (R X : Pt) (z : ℕ) :=
  R.filter fun y => S.halo {y} (S.U \ R) ⊆ X ∧ y ∉ S.adj z

lemma gather (hr : 1 ≤ r) (hp : S.n ≤ p*R.card) (big : p*(2*(r+(v+1))+1) ≤ S.n)
    (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    ∃ X ⊆ S.U \ R, X.card = v ∧ p*(S.ex R X).card ≤ 2*S.n := by
  obtain ⟨B,br,c,small,ht⟩ := S.select_base hp big dense
  let X := S.halo B (S.U \ R)
  have eq : X.card = v := (S.full c br ht (fun _ hx =>
    ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_sdiff.mp (mem_filter.mp hx).1).2,
      (mem_filter.mp hx).2⟩)).1
  refine ⟨X,filter_subset _ _,eq,?_⟩
  let T := (S.ex R X \ B).filter fun x => insert x B ∉ S.flaws R
  have bound : T.card ≤ v+1 := by
    by_contra! h
    obtain ⟨_,x,hx,sub⟩ := S.full c br h (fun _ hi =>
      ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hi).1).1).1,
        (mem_sdiff.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩)
    obtain ⟨hs,go⟩ := mem_filter.mp hx
    obtain ⟨hx',xb⟩ := mem_sdiff.mp hs
    obtain ⟨xr,no⟩ := mem_filter.mp hx'
    exact no (S.transfer hr br c rfl eq xr xb go sub)
  have sub : S.ex R X ⊆ B ∪ extBad (S.flaws R) R B ∪ T := by
    intro x hx
    have xr := (mem_filter.mp hx).1
    unfold T extBad
    grind
  have g := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) bound))
  rw [c] at g
  have h := Nat.mul_le_mul_left p g
  rw [mul_add,mul_add] at h
  rw [mul_add,mul_left_comm p 2,mul_add] at big
  rw [mul_assoc] at small
  omega

lemma side_small (hp : X.card = v) (z : ℕ) (hz : z ∈ X)
    (big : p*(2*(r+(v+1))+1) ≤ S.n) (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    p*(S.side R X z).card < S.n := by
  by_contra! bad
  obtain ⟨B,hb,c⟩ := S.every (show S.side R X z ⊆ R from filter_subset _ _) bad big dense
  have sub : S.halo B (S.U \ R) ⊆ X.erase z := by
    intro i hi
    obtain ⟨h,j,hj,ji⟩ := mem_filter.mp hi
    obtain ⟨_,s,n⟩ := mem_filter.mp (hb hj)
    have ne : i ≠ z := fun he => n (he ▸ ji)
    exact mem_erase.mpr ⟨ne,s (mem_filter.mpr ⟨h,j,mem_singleton_self _,ji⟩)⟩
  have := card_le_card sub
  have := card_erase_lt_of_mem hz
  omega

lemma collect (hr : 1 ≤ r) (ru : R ⊆ S.U) (hp : S.n ≤ p*R.card)
    (heavy : p*(S.n-R.card) ≤ S.n)
    (big : p*(2*(r+(v+1))+1) ≤ S.n)
    (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    ∃ X ⊆ S.U, X.card = v ∧ p*(S.link (S.U \ X)).card ≤ (v+3)*S.n := by
  obtain ⟨X,xr,c,ex⟩ := S.gather hr hp big dense
  have xu := xr.trans sdiff_subset
  refine ⟨X,xu,c,?_⟩
  let Y := X.biUnion (S.side R X)
  have ey : p*Y.card ≤ v*S.n := by
    apply (Nat.mul_le_mul_left p (card_biUnion_le (s := X) (t := S.side R X))).trans
    rw [mul_sum]
    exact (simple_sum (I := X) (f := fun z => p*(S.side R X z).card)
      (b := S.n) (fun z hz => (S.side_small c z hz big dense).le)).trans (by rw [c])
  have sub : S.link (S.U \ X) ⊆ S.U \ R ∪ S.ex R X ∪ Y := by
    intro y hy
    obtain ⟨hu,z,hz,hp⟩ := mem_filter.mp hy
    obtain ⟨yu,yx⟩ := mem_sdiff.mp hu
    rw [Finset.sdiff_sdiff_eq_self xu] at hz
    by_cases yr : y ∈ R
    · by_cases h : S.halo {y} (S.U \ R) ⊆ X
      · exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr
          ⟨yr,h,fun ha => (mem_filter.mp ha).2.2 hp⟩⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yr,h⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨yu,yr⟩))
  have g := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))
  rw [card_sdiff_of_subset ru] at g
  have le := Nat.mul_le_mul_left p g
  rw [mul_add,mul_add] at le
  change _ ≤ p*(S.n-R.card) + p*(S.ex R X).card + p*Y.card at le
  rw [add_mul]
  omega
end Panurge.Scene
