namespace ImplicationFrontier

abbrev Cell := Nat × Nat

-- The positive entries of Table 1 (ePrint 2020/596, 13 October 2021).
def implications : Nat → List Nat
  | 1 => [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14]
  | 2 => [5, 6, 7, 11, 12, 13, 14]
  | 3 => [7, 8, 9, 13, 14]
  | 4 => [5, 7, 9, 10, 11, 13, 14]
  | 5 => [7, 11, 13, 14]
  | 6 => [11, 14]
  | 7 => [13, 14]
  | 8 => [9, 13, 14]
  | 9 => [13, 14]
  | 10 => [11, 14]
  | 11 => [14]
  | 12 => [13, 14]
  | 13 => [14]
  | _ => []

-- The question marks, in row order.
def openCells : List Cell := [
  (2, 9),
  (3, 1), (3, 4), (3, 5), (3, 6), (3, 10), (3, 11),
  (4, 6), (5, 6), (5, 9),
  (7, 5), (7, 6), (7, 9), (7, 11),
  (8, 1), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (8, 10), (8, 11),
  (9, 4), (9, 5), (9, 6), (9, 7), (9, 10), (9, 11),
  (10, 6), (11, 6),
  (12, 2), (12, 5), (12, 6), (12, 7), (12, 9), (12, 11),
  (13, 5), (13, 6), (13, 7), (13, 9), (13, 11)]

def reaches (a b : Nat) : Bool := a == b || (implications a).contains b

-- A non-implication a ⇏ b gives c ⇏ d if a ⇒ c and d ⇒ b.
def covers (hypothesis target : Cell) : Bool :=
  reaches hypothesis.1 target.1 && reaches target.2 hypothesis.2

def frontier : List Cell :=
  openCells.filter fun r => openCells.all fun h => h == r || !(covers h r)

def closedBy (hypotheses : List Cell) : List Cell :=
  openCells.filter fun cell => hypotheses.any fun h => covers h cell

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem frontier_exact : frontier = [(2, 9), (3, 11), (4, 6), (8, 7), (12, 7), (12, 11)] := by
  decide

theorem frontier_suffices : closedBy frontier = openCells := by decide

theorem frontier_necessary (hypotheses : List Cell)
    (valid : ∀ h ∈ hypotheses, h ∈ openCells) (closes : closedBy hypotheses = openCells) :
    ∀ r ∈ frontier, r ∈ hypotheses := by
  intro r hr
  have root := List.mem_filter.mp hr
  have closed : r ∈ closedBy hypotheses := closes.symm ▸ root.1
  obtain ⟨h, hh, coversRoot⟩ := List.any_eq_true.mp (List.mem_filter.mp closed).2
  have only := List.all_eq_true.mp root.2 h (valid h hh)
  simp [coversRoot] at only
  simpa [only] using hh

theorem closure_sizes :
    openCells.length = 41 ∧
    frontier.map (fun h => (closedBy [h]).length) = [5, 23, 7, 10, 5, 7] ∧
    frontier.map (fun h =>
      openCells.length - (closedBy (frontier.filter (· != h))).length) = [5, 13, 4, 3, 1, 2] := by
  decide

theorem c0032_unique_largest :
    (openCells.filter fun h => (closedBy [h]).length ≥ 23) = [(3, 11)] := by
  decide

end ImplicationFrontier
