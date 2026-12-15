import Rank
import Joint

namespace WitnessDescent.Reverse.Joint
open Finset
open scoped Classical
noncomputable section

variable {u : ℕ → ℤ} {s a i j t N : ℕ} {q b z v g d : ℤ} {x y : Query}

def Can (u : ℕ → ℤ) (s i : ℕ) (y : Query) :=
  ∃ a ≤ i, AtPoint u s a y

def hits (u : ℕ → ℤ) (s i : ℕ) (ys : List Query) :=
  (ys.filter fun y => decide (Can u s i y)).length

def misses (u : ℕ → ℤ) (s i : ℕ) (ys : List Query) :=
  (ys.filter fun y => decide (¬ Can u s i y)).length

variable {ys : List Query} {k : ℕ}

lemma count_both : hits u s i ys + misses u s i ys = ys.length := by
  unfold hits misses
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases hh : Can u s i y <;> simp [hh] at * <;> omega

lemma hits_keep (h : UnitWalk u N) (hs : s ≤ N) (hq : 0 < q)
    (hc : Bound q g u s) (his : i ≤ s) (hx : AtPoint u s i x) (hd : Aligned u s i d) :
    hits u s i (viable q g x d ys) = hits u s i ys := by
  unfold hits viable
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro y _
  by_cases hy : Can u s i y
  · obtain ⟨a,ha,hy'⟩ := hy
    obtain ⟨e,he,_⟩ := arrives h hs hq hc ha his hx hd hy'
    simp [he]
  · simp [hy]

lemma latest (hk : k+1 ≤ hits u s i ys) :
    ∃ y ∈ ys, ∃ a ≤ i, AtPoint u s a y ∧ k ≤ hits u s a (ys.erase y) := by
  let P (j : ℕ) := ∃ y ∈ ys, AtPoint u s j y
  let a := Nat.findGreatest P i
  have hh : 0 < hits u s i ys := by omega
  obtain ⟨w,hw,hp⟩ := List.length_filter_pos_iff.mp hh
  obtain ⟨j,hj,hj'⟩ := of_decide_eq_true hp
  have hpa : P a := Nat.findGreatest_spec hj (show P j from ⟨w,hw,hj'⟩)
  obtain ⟨y,hy,ha⟩ := hpa
  have ha' : a ≤ i := Nat.findGreatest_le i
  refine ⟨y,hy,a,ha',ha,?_⟩
  have he : hits u s i ys = hits u s a ys := by
    unfold hits
    congr 1
    apply List.filter_congr
    intro x hx
    have eq : Can u s i x ↔ Can u s a x := by
      constructor
      · rintro ⟨b,hb,hb'⟩
        exact ⟨b,Nat.le_findGreatest hb (show P b from ⟨x,hx,hb'⟩),hb'⟩
      · rintro ⟨b,hb,hb'⟩
        exact ⟨b,hb.trans ha',hb'⟩
    simp [eq]
  have h1 : hits u s a ys = hits u s a (y::ys.erase y) :=
    ((List.perm_cons_erase hy).filter _).length_eq
  have h2 : Can u s a y := ⟨a,le_rfl,ha⟩
  rw [he,h1] at hk
  simpa [hits,h2] using hk

lemma feasible (h : UnitWalk u N) (hs : s ≤ N) (hq : 0 < q)
    (hc : Bound q g u s) (his : i ≤ s) (hx : AtPoint u s i x)
    (hd : Aligned u s i d) (hk : k ≤ hits u s i ys) :
    meet q g x d ys k = true := by
  induction k generalizing i x d ys with
  | zero => rfl
  | succ k ih =>
    let ws := viable q g x d ys
    have hk' : k+1 ≤ hits u s i ws := by
      unfold ws
      rwa [hits_keep h hs hq hc his hx hd]
    have hl : ¬ ws.length < k+1 := by
      have hb := count_both (u := u) (s := s) (i := i) (ys := ws)
      omega
    rw [meet,if_neg hl]
    split
    · rfl
    · apply List.any_eq_true.mpr
      obtain ⟨y,hy,a,ha,hy',hk''⟩ := latest hk'
      obtain ⟨e,he,hd'⟩ := arrives h hs hq hc ha his hx hd hy'
      refine ⟨y,hy,?_⟩
      rw [he]
      exact ih (ha.trans his) hy' hd' hk''

end
end WitnessDescent.Reverse.Joint
