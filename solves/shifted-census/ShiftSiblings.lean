import ShiftSharp

/-! A rank-sensitive version of the finite tree test.
For siblings only the smaller of the two changed rows has to be read.
The two old rows already pay for its length plus the old width. -/

namespace Shift

variable {w u v : Word} {a b : ℕ}

private theorem dyadic_above (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n < 2^k ∧ 2^k ≤ 2*n := by
  have ex : ∃ k : ℕ, n < 2^k := ⟨n, Nat.lt_two_pow_self⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  generalize h : Nat.find ex = j
  cases j with
  | zero => simp; omega
  | succ j =>
    have hle : 2^j ≤ n := le_of_not_gt fun z => by
      have := Nat.find_min' ex z
      omega
    rw [pow_succ]
    omega

private theorem two_rows (ha : a ∈ w) (hb : b ∈ w) (ne : a ≠ b) :
    a+1 + (b+1) ≤ boxes w := by
  induction w with
  | nil => simp at ha
  | cons x xs ih =>
    rw [boxes]
    rcases List.mem_cons.mp ha with rfl | hat
    · have := small_boxes xs b ((List.mem_cons.mp hb).resolve_left (Ne.symm ne))
      omega
    rcases List.mem_cons.mp hb with rfl | hb
    · have := small_boxes xs a hat
      omega
    · have := ih hat hb
      omega

private theorem bump_data (gw : Good w) (bu : u ∈ bumps w) :
    ∃ a ∈ w, a ∉ u ∧ u.length = w.length ∧
      ∀ i, i ∈ u ↔ i = a+1 ∨ (i ≠ a ∧ i ∈ w) := by
  obtain ⟨l,a,r,rfl,rfl⟩ := mem_bumps.mp bu
  have e := List.pairwise_append.mp gw
  have hl : a ∉ l := fun ha => lt_irrefl a (e.2.2 a ha a (by simp))
  have hr : a ∉ r := fun ha => lt_irrefl a ((good_cons.mp e.2.1).1 a ha)
  refine ⟨a, by simp, by simp [hl,hr], by simp, ?_⟩
  intro i
  by_cases h : i = a
  · simp [h,hl,hr]
  · simp [h, or_comm, or_assoc]

/-- Siblings of a strict partition with n boxes can be distinguished by
depth 2(n + 1) + ⌊(n - 1)/2⌋. The empty parent has only one child. -/
theorem sibling_depth (gw : Good w) (hu : u ∈ kids w) (hv : v ∈ kids w)
    (t : Twin (2*(boxes w+1) + (boxes w-1)/2) u v) : u = v := by
  obtain ⟨k,lo,hi⟩ := dyadic_above (boxes w+1) (by omega)
  have gu := (mem_kids.mp hu).2
  have gv := (mem_kids.mp hv).2
  have par := (t.trim (k:=2^k) (by omega)).parity gu gv
    ((small_kid (small_boxes w) hu).weaken (by omega))
    ((small_kid (small_boxes w) hv).weaken (by omega))
  have read (i j : ℕ) (hiw : i ∈ w) (hjw : j ∈ w) (lt : i < j) :
      i ∈ u ↔ i ∈ v := by
    have sum := two_rows hiw hjw lt.ne
    have small : Small (boxes w - (i+1)) w := by
      intro x hx
      by_cases e : i = x
      · omega
      · have := two_rows hiw hx e
        omega
    exact entry_read gu gv (small_kid small hu) (small_kid small hv) (k:=k)
      (by omega) (t.trim (by omega))
  rcases (mem_kids.mp hu).1 with ins | bu <;> rcases (mem_kids.mp hv).1 with add | bv
  · exact ins.trans add.symm
  · obtain ⟨_,_,_,l,_⟩ := bump_data gw bv
    rw [ins,List.length_cons,l] at par
    unfold oddI at par
    omega
  · obtain ⟨_,_,_,l,_⟩ := bump_data gw bu
    rw [add,List.length_cons,l] at par
    unfold oddI at par
    omega
  · obtain ⟨a,ha,na,_,ea⟩ := bump_data gw bu
    obtain ⟨b,hb,nb,_,eb⟩ := bump_data gw bv
    rcases lt_trichotomy a b with lt | eq | gt
    · exact (na ((read a b ha hb lt).mpr ((eb a).mpr (.inr ⟨lt.ne,ha⟩)))).elim
    · subst b
      exact List.Pairwise.eq_of_mem_iff gu gv (fun i => (ea i).trans (eb i).symm)
    · exact (nb ((read b a hb ha gt).mp ((ea b).mpr (.inr ⟨gt.ne,hb⟩)))).elim

end Shift
