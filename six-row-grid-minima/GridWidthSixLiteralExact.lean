module

public import GridWidthSixTrace
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace GridWidthSix

private lemma distinct_extension (present : Column) (history : GridHistory) :
    (extendGridHistory present history).Nodup := by
  unfold extendGridHistory extendHistory
  apply List.Nodup.filterMap _ (List.nodup_finRange _)
  intro a b target ha hb
  change (checkedChoice present history.state a).map (fun s => ⟨a :: history.verticals, s⟩) = some target at ha
  change (checkedChoice present history.state b).map (fun s => ⟨b :: history.verticals, s⟩) = some target at hb
  cases hA : checkedChoice present history.state a with
  | none => simp [hA] at ha
  | some sa =>
    cases hB : checkedChoice present history.state b with
    | none => simp [hB] at hb
    | some sb =>
      simp only [hA, hB, Option.map_some, Option.some.injEq] at ha hb
      exact (List.cons.inj (congrArg History.verticals (ha.trans hb.symm))).1

lemma gridHistories_nodup (start : FrontierIndex) (word : List Column) :
    (gridHistories start word).Nodup := by
  induction word using List.reverseRecOn with
  | nil => simp [gridHistories, gridHistoriesFrom]
  | append_singleton tail present ih =>
    rw [gridHistories_snoc]
    apply List.nodup_flatMap.mpr
    refine ⟨fun history _ => distinct_extension present history, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hne => ?_) ih
    intro target hat hbt
    obtain ⟨v, hA, _⟩ := (mem_extend present a target).mp hat
    obtain ⟨u, hB, _⟩ := (mem_extend present b target).mp hbt
    have he : a.verticals = b.verticals := (List.cons.inj (hA.symm.trans hB)).2
    have ha' := (mem_gridHistories start tail a).mp ha
    have hb' := (mem_gridHistories start tail b).mp hb
    rw [he, hb'] at ha'
    have st : a.state = b.state := (Option.some.inj ha').symm
    exact hne (by cases a; cases b; simp_all)

lemma traceRev_length {start state : FrontierIndex} {word : List Column} {vs : List (Fin 32)}
    (h : traceRev start word vs = some state) : word.length = vs.length := by
  induction word generalizing vs state with
  | nil => cases vs <;> simp_all [traceRev]
  | cons present tail ih =>
    cases vs with
    | nil => simp [traceRev] at h
    | cons v vt =>
      simp only [traceRev] at h
      cases ht : traceRev start tail vt with
      | none => simp [ht] at h
      | some d => simp [ih ht]

def completedHistories (word : List Column) : List GridHistory :=
  (gridHistories 0 word).filter finishedHistory

private lemma mem_completed (word : List Column) (history : GridHistory) :
    history ∈ completedHistories word ↔ history ∈ gridHistories 0 word ∧ history.state = 1 := by
  simp [completedHistories, finishedHistory]

def verticalHistory {word : List Column} (edges : ColumnEdgeArray word.length) : GridHistory :=
  ⟨(List.ofFn (fun i => (edges i).1)).reverse, 1⟩

private lemma verticalHistory_mem {word : List Column} {edges : ColumnEdgeArray word.length}
    (h : LiteralHamiltonianCycle word edges) : verticalHistory edges ∈ completedHistories word := by
  apply (mem_completed word _).mpr
  exact ⟨(mem_plan 0 word (fun i => (edges i).1) 1).mpr
    ((followPlan_completes word (fun i => (edges i).1) 0).mpr
      ⟨edges, fun _ => rfl, (start_layout word edges).mpr h⟩), rfl⟩

private lemma verticalHistory_inj {word : List Column} {a b : ColumnEdgeArray word.length}
    (ha : LiteralHamiltonianCycle word a) (hb : LiteralHamiltonianCycle word b)
    (he : verticalHistory a = verticalHistory b) : a = b := by
  have h := congrArg (fun h : GridHistory => h.verticals.reverse) he
  simp only [verticalHistory, List.reverse_reverse] at h
  exact literalCycle_eq_of_vertical ha hb (congrFun (List.ofFn_injective h))

private lemma verticalHistory_surj {word : List Column} {history : GridHistory}
    (h : history ∈ completedHistories word) :
    ∃ edges : ColumnEdgeArray word.length, LiteralHamiltonianCycle word edges ∧ verticalHistory edges = history := by
  obtain ⟨hHist, hState⟩ := (mem_completed word history).mp h
  have ht := (mem_gridHistories 0 word history).mp hHist
  have hLen := traceRev_length ht
  simp only [List.length_reverse] at hLen
  let vs := history.verticals.reverse
  have hN : word.length = vs.length := by simpa [vs] using hLen
  let vertical : VerticalPlan word := fun i => vs.get (i.cast hN)
  have hList : List.ofFn vertical = vs := by
    unfold vertical
    exact (List.ofFn_congr hN.symm vs.get).symm.trans (List.ofFn_get vs)
  have hRecord : history = ⟨(List.ofFn vertical).reverse, 1⟩ := by
    rcases history with ⟨v, s⟩
    have hs : s = 1 := hState
    subst s
    simp only [hList, vs, List.reverse_reverse]
  rw [hRecord] at hHist
  have hp := (mem_plan 0 word vertical 1).mp hHist
  obtain ⟨edges, hVert, hLayout⟩ := (followPlan_completes word vertical 0).mp hp
  refine ⟨edges, (start_layout word edges).mp hLayout, ?_⟩
  rw [hRecord]
  unfold verticalHistory
  rw [show (fun i => (edges i).1) = vertical from funext hVert]

private lemma unique_history_iff (word : List Column) :
    (∃! history, history ∈ completedHistories word) ↔ LiteralUnique word := by
  constructor
  · rintro ⟨history, hHist, hUnique⟩
    obtain ⟨edges, hEdges, hRepr⟩ := verticalHistory_surj hHist
    refine ⟨edges, hEdges, ?_⟩
    intro other hOther
    apply verticalHistory_inj hOther hEdges
    exact (hUnique _ (verticalHistory_mem hOther)).trans hRepr.symm
  · rintro ⟨edges, hEdges, hUnique⟩
    refine ⟨verticalHistory edges, verticalHistory_mem hEdges, ?_⟩
    intro history hHist
    obtain ⟨other, hOther, hRepr⟩ := verticalHistory_surj hHist
    exact hRepr.symm.trans (congrArg verticalHistory (hUnique _ hOther))

private lemma unique_mem_iff_length {α : Type*} (list : List α) (hNodup : list.Nodup) :
    (∃! a, a ∈ list) ↔ list.length = 1 := by
  cases list with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b rest =>
      simp only [List.length_cons, Nat.succ.injEq, Nat.succ_ne_zero, iff_false]
      rintro ⟨x, _, hUnique⟩
      have he := (hUnique a (by simp)).trans (hUnique b (by simp)).symm
      exact (List.nodup_cons.mp hNodup).1 (by simp [he])

/-- The computed uniqueness condition is literal uniqueness of the selected
undirected Hamiltonian edge set of the induced grid. -/
theorem literalUnique_iff_uniquelyHamiltonian (word : List Column) :
    LiteralUnique word ↔ uniquelyHamiltonian word := by
  have hn : (completedHistories word).Nodup := (gridHistories_nodup 0 word).filter finishedHistory
  rw [← unique_history_iff, unique_mem_iff_length _ hn,
    uniquelyHamiltonian_iff_count_one, ← gridHistories_count]
  rw [historiesAt, List.countP_eq_length_filter]
  rfl

/-- The exact deletion minimum for literal six-row induced grids with
exactly one undirected Hamiltonian cycle, at every length at least sixteen. -/
theorem literal_exact_grid_minimum (n : ℕ) (hn : 16 ≤ n) :
    (∀ word : List Column, word.length = n → LiteralUnique word → 2 * (n / 5) + 2 ≤ cost word) ∧
    (∃ word : List Column, word.length = n ∧ cost word = 2 * (n / 5) + 2 ∧ LiteralUnique word) := by
  simpa only [literalUnique_iff_uniquelyHamiltonian] using exact_grid_minimum n hn

/-- The same literal formulation also certifies the initial tabulated
minima at lengths two through fifteen. -/
theorem literal_exact_all_lengths (n : ℕ) (hn : 2 ≤ n) :
    (∀ word : List Column, word.length = n → LiteralUnique word → predicted n ≤ cost word) ∧
    (∃ word : List Column, word.length = n ∧ cost word = predicted n ∧ LiteralUnique word) := by
  have valid (word : List Column) : accepted word ↔ LiteralUnique word :=
    (accepted_iff_uniquelyHamiltonian word).trans (literalUnique_iff_uniquelyHamiltonian word).symm
  refine ⟨?_, ?_⟩
  · intro word he hl
    have h := lower_accepted (by omega : 2 ≤ word.length) ((valid word).mpr hl)
    rwa [he] at h
  · obtain ⟨word, hLen, hCost, hA⟩ := attained n hn
    exact ⟨word, hLen, hCost, (valid word).mp hA⟩

theorem literal_short_values : (List.range 14).map (fun i => predicted (i + 2)) =
    [0, 2, 2, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6] := by decide +kernel

#print axioms literal_exact_all_lengths

end GridWidthSix
