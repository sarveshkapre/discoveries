import PlayProof
import Guide

namespace WitnessDescent.Reverse.Joint
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {s a i j t N : ℕ} {q b z v g d cap : ℤ} {x y : Query}
variable {cs : List Cell} {ds : List Query}

lemma chosen {tape : ByteArray} {p count : ℕ} (m : x ∈ pick tape p count ds.reverse) :
    x ∈ ds := by
  obtain ⟨i,_,e⟩ := List.mem_filterMap.mp m
  exact List.mem_reverse.mp (List.mem_of_getElem? e)

lemma valid_test (h : UnitWalk u N) (hf : Forced u N) (hq : 0 < q)
    (st : ∀ j < N, 0 < credit q u j N) (hs : s ≤ N)
    (hg : Good q u N s s cs)
    (hh : ∀ j, s ≤ j → j < N → 2 ≤ u j)
    (tape : ByteArray) (p count : ℕ) :
    let ws := pick tape p count (cs.filterMap Cell.live).reverse
    meet q (credit q u s N-1) zero 0 ws ws.length = true := by
  intro ws
  by_cases he : s=N
  · subst s
    cases hg with
    | nil => simp [ws,pick,meet]
    | cons hi _ _ _ => omega
  have hc : Bound q (credit q u s N-1) u s := by
    intro j hj
    have h1 := st j (by omega)
    have h2 : D u j s + D u s N = D u j N := sum_Ico_consecutive _ hj hs
    unfold credit at *
    linarith
  have all : ∀ x ∈ ws, Can u s s x := fun x hx => need_all hf hg le_rfl hh x (chosen hx)
  apply feasible h hs hq hc le_rfl home start
  unfold hits
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (all x hx))]

lemma right_none (p : Option ℕ) (f : ℕ → Option ℕ) (e : ∀ r, f r = none) :
    nextPair p f = none := by cases p <;> simp [nextPair,e]

/-- A positive record which stays in the guide has only forced
departures. A larger record is kept open automatically. -/
lemma cannot_close (h : UnitWalk u N) (hf : Forced u N) (hq : 0 < q)
    (st : ∀ j < N, 0 < credit q u j N)
    (high : ∀ j ≤ N, credit q u j N ≤ cap → 2 ≤ u j)
    (hu : u 0 ≤ 0) (tape : ByteArray)
    (hg : Good q u N s s cs) (hd : Forbid u N s ds) (hs : s ≤ N)
    (past : ∀ j, s < j → j < N → 2 ≤ u j) (fuel p : ℕ) :
    inspectTree q cap tape fuel p (credit q u s N) cs ds = none := by
  induction fuel generalizing s cs ds p with
  | zero => rfl
  | succ k ih =>
    rw [inspectTree]
    split
    · rfl
    rename_i low
    have here := high s hs (le_of_not_gt low)
    have hh : ∀ j, s ≤ j → j < N → 2 ≤ u j := by
      intro j sj jn
      rcases sj.eq_or_lt with rfl|l
      · exact here
      · exact past j l jn
    dsimp only
    split
    · cases s with
      | zero => omega
      | succ s =>
        have hm := forbid_step hd
        rcases h s hs with he | he
        · obtain ⟨hc,hg'⟩ := prepend_up hg hs he
          rw [show u (s+1)-u s = 1 by omega] at hm
          have e := ih hg' hm (by omega) (fun j hj => hh j hj) (p+1)
          rw [hc] at e
          rw [e];rfl
        · obtain ⟨hc,hg'⟩ := prepend_down hg hs he
          rw [show u (s+1)-u s = -1 by omega] at hm
          have hd' : Forbid u N s (⟨-1,-1⟩::ds.map (step (-1))) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | h'
            · exact ⟨s,le_rfl,hs,he,by simp,by simp [want]⟩
            · exact hm x h'
          apply right_none
          intro r
          have e := ih hg' hd' (by omega) (fun j hj => hh j hj) r
          rw [hc] at e
          exact e
    split
    · have start' : (!cs.isEmpty && decide (credit q u s N ≤ 0)) = false := by
        by_cases eq : s = N
        · subst s
          cases hg with
          | nil => rfl
          | cons hi _ _ _ => omega
        · simp [not_le.mpr (st s (by omega))]
      simp [start',forbid_ok hd hf hh]
    · simp only [valid_test h hf hq st hs hg hh, if_true]

end
end WitnessDescent.Reverse.Joint
