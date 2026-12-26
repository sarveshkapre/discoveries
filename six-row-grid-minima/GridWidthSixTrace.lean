module

public import GridWidthSixHistories
public import GridWidthSixSplice
public import GridWidthSixCounts

@[expose] public section

namespace GridWidthSix

abbrev GridHistory := History 52 (Fin 32)

def finishedHistory (history : GridHistory) : Bool := history.state == 1

def extendGridHistory (present : Column) : GridHistory → List GridHistory :=
  extendHistory (List.finRange 32) (checkedChoice present)

def gridHistoriesFrom (history : List GridHistory) : List Column → List GridHistory
  | [] => history
  | present :: tail => gridHistoriesFrom (history.flatMap (extendGridHistory present)) tail

def gridHistories (start : FrontierIndex) (word : List Column) : List GridHistory :=
  gridHistoriesFrom [⟨[], start⟩] word

lemma checked_weight (present : Column) (source target : FrontierIndex) :
    choiceCount (List.finRange 32) (checkedChoice present) source target = structuralWeight present source target := by
  unfold choiceCount structuralWeight structuralCount
  rw [List.countP_eq_length_filter]
  have h : (fun v => checkedChoice present source v == some target) =
      (fun v => structuralChoice present source v == some target.val) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, checkedChoice_iff]
  rw [h]

theorem histories_counts (word : List Column) (histories : List GridHistory) :
    historiesAt (gridHistoriesFrom histories word) = structuralCounts (historiesAt histories) word := by
  induction word generalizing histories with
  | nil => rfl
  | cons present tail ih =>
    rw [gridHistoriesFrom, ih, structuralCounts]
    have hCount : historiesAt (histories.flatMap (extendGridHistory present)) =
        countUpdate (historiesAt histories) (structuralWeight present) := by
      funext target
      rw [extendGridHistory, history_count_update]
      congr 1
      funext source target
      exact checked_weight present source target
    rw [hCount]

lemma start_history_counts : historiesAt ([⟨[], 0⟩] : List GridHistory) = startingCounts := by
  funext target
  revert target
  unfold historiesAt startingCounts
  decide +kernel

lemma gridHistories_count (word : List Column) :
    historiesAt (gridHistories 0 word) 1 = structuralCounts startingCounts word 1 := by
  unfold gridHistories
  rw [histories_counts, start_history_counts]

private lemma gridHistoriesFrom_append (start : List GridHistory) (left right : List Column) :
    gridHistoriesFrom start (left ++ right) = gridHistoriesFrom (gridHistoriesFrom start left) right := by
  induction left generalizing start with
  | nil => rfl
  | cons m ms ih => simp only [List.cons_append, gridHistoriesFrom, ih]

lemma gridHistories_snoc (start : FrontierIndex) (word : List Column) (present : Column) :
    gridHistories start (word ++ [present]) = (gridHistories start word).flatMap (extendGridHistory present) := by
  unfold gridHistories
  rw [gridHistoriesFrom_append]
  rfl

lemma mem_extend (present : Column) (history target : GridHistory) :
    target ∈ extendGridHistory present history ↔
    ∃ v : Fin 32, target.verticals = v :: history.verticals ∧
      checkedChoice present history.state v = some target.state := by
  unfold extendGridHistory extendHistory
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, h⟩
    cases hv : checkedChoice present history.state v with
    | none => simp [hv] at h
    | some d =>
      simp only [hv, Option.map_some, Option.some.injEq] at h
      subst target
      exact ⟨v, rfl, hv⟩
  · rintro ⟨v, hV, hS⟩
    exact ⟨v, by simp [hS, ← hV]⟩

def traceRev (start : FrontierIndex) : List Column → List (Fin 32) → Option FrontierIndex
  | [], [] => some start
  | present :: tail, v :: vs => (traceRev start tail vs).bind fun state => checkedChoice present state v
  | _, _ => none

lemma mem_gridHistories (start : FrontierIndex) (word : List Column) (history : GridHistory) :
    history ∈ gridHistories start word ↔ traceRev start word.reverse history.verticals = some history.state := by
  induction word using List.reverseRecOn generalizing history with
  | nil =>
    obtain ⟨vs, s⟩ := history
    cases vs <;> simp [gridHistories, gridHistoriesFrom, traceRev, eq_comm]
  | append_singleton tail present ih =>
    rw [gridHistories_snoc, List.mem_flatMap, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    constructor
    · rintro ⟨previous, previous_mem, h⟩
      obtain ⟨v, hv, hT⟩ := (mem_extend present previous history).mp h
      rw [hv, traceRev, (ih previous).mp previous_mem]
      exact hT
    · intro h
      obtain ⟨vs, s⟩ := history
      cases vs with
      | nil => simp [traceRev] at h
      | cons v vs =>
        change ((traceRev start tail.reverse vs).bind fun x => checkedChoice present x v) = some s at h
        cases ho : traceRev start tail.reverse vs with
        | none => simp [ho] at h
        | some before =>
          refine ⟨⟨vs, before⟩, (ih _).mpr ho, (mem_extend _ _ _).mpr ⟨v, rfl, ?_⟩⟩
          simpa [ho] using h

private lemma traceRev_append (start : FrontierIndex) (word : List Column) (vs : List (Fin 32))
    (h : word.length = vs.length) (present : Column) (v : Fin 32) :
    traceRev start (word ++ [present]) (vs ++ [v]) =
      (checkedChoice present start v).bind fun s => traceRev s word vs := by
  induction word generalizing vs with
  | nil =>
    cases vs <;> simp_all [traceRev]
  | cons m ms ih =>
    cases vs with
    | nil => simp at h
    | cons u us =>
      have hLen : ms.length = us.length := by simpa using h
      simp only [List.cons_append, traceRev]
      rw [ih _ hLen]
      cases checkedChoice present start v <;> rfl

private lemma traceRev_plan (word : List Column) (vertical : VerticalPlan word) (state : FrontierIndex) :
    traceRev state word.reverse (List.ofFn vertical).reverse = followPlan state word vertical := by
  induction word generalizing state with
  | nil => simp [traceRev, followPlan, List.ofFn_zero]
  | cons present tail ih =>
    rw [List.ofFn_succ]
    simp only [List.reverse_cons]
    rw [traceRev_append _ _ _ (by simp)]
    unfold followPlan
    cases checkedChoice present state (vertical 0) <;> simp [ih]

/-- The history list contains exactly the completed vertical plans. -/
theorem mem_plan (start : FrontierIndex) (word : List Column) (vertical : VerticalPlan word) (state : FrontierIndex) :
    ⟨(List.ofFn vertical).reverse, state⟩ ∈ gridHistories start word ↔
      followPlan start word vertical = some state := by
  rw [mem_gridHistories]
  exact congrArg (· = some state) (traceRev_plan word vertical start) |>.to_iff

end GridWidthSix
