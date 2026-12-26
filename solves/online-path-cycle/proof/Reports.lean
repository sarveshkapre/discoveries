import ArrivalModel
import History

/-!
# Equivalence of addresses and reports

At a fixed time the packed address and the public transcript determine each other.
A time with no new edge is still a separate step.
-/


namespace Seven.History

private theorem reports (t a : ℕ) (l : List ℕ) :
    (observed t (a :: l)).toFinset = (walk a l).toFinset.filter (fun e => e.1 ≤ t) := by
  induction l generalizing a with
  | nil => simp [observed, walk]
  | cons b l ih =>
    rw [observed, walk, List.toFinset_cons, Finset.filter_insert]
    by_cases h : max a b ≤ t <;> simp only [report, h, if_true, if_false, List.toFinset_cons, ih]

/-- Reading the dealer's address recovers exactly the set of reports. -/
theorem readback {q : List ℕ} (hq : q.Perm [0, 1, 2, 3, 4, 5, 6]) (t : V) :
    (unpack (key q t.val).2).toFinset = transcript t.val q := by
  obtain ⟨p, hp, hr⟩ := Seven.cut q hq
  have k : (key q t.val).2 = visible t.val (tour p) := by
    simp only [key, factor hp, transcript, invariant hr]
  have hu : (unpack (visible t.val (tour p))).toFinset = (observed t.val (tour p)).toFinset := by
    ext e
    simp only [List.mem_toFinset]
    exact (unpacks p hp t).mem_iff.symm
  rw [k, hu]
  unfold transcript
  rw [invariant hr]
  obtain ⟨a, b, c, d, e, f, rfl, _⟩ := shape hp
  exact reports t.val a [b, c, d, e, f, 6, a]

/-- Equality of addresses is exactly equality of the public information at that time. -/
theorem same_information {q r : List ℕ} (hq : q.Perm [0, 1, 2, 3, 4, 5, 6])
    (hr : r.Perm [0, 1, 2, 3, 4, 5, 6]) (t : V) :
    key q t.val = key r t.val ↔ transcript t.val q = transcript t.val r := by
  constructor
  · intro h
    rw [← readback hq t, ← readback hr t, h]
  · intro h
    simp only [key, h]

end Seven.History
