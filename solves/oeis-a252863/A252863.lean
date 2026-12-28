import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! # Eulerian paths in the width-five Congo strip (A252863)

Four ports in increasing transverse order meet a cut. A transition system
chooses one pairing at each vertex of degree four. Color selected edge
components true. The two ends are false. A nonempty coloring with those
boundary conditions witnesses a detached circuit.
-/

namespace Congo

/-- The transverse coordinates on the two kinds of slices of the strip. -/
theorem slices (x y : ℤ) (h : |x - y| ≤ 2) :
    (if (x + y) % 2 = 0 then (x - y = -2 ∨ x - y = 0 ∨ x - y = 2)
    else (x - y = -1 ∨ x - y = 1)) := by
  simp only [abs_eq_max_neg] at h
  split <;> omega

theorem edges (x y z w : ℤ) :
    |x - z| + |y - w| = 1 ↔
      |(x + y) - (z + w)| = 1 ∧ |(x - y) - (z - w)| = 1 := by
  simp only [abs_eq_max_neg]
  omega

/-- The three choices at a four-valent vertex, inputs listed first. -/
inductive Turn
  | straight | cross | join
  deriving DecidableEq

instance : Fintype Turn where
  elems := {.straight, .cross, .join}
  complete t := by cases t <;> simp

/-- Connectivity of the four exposed edges, or an internal circuit. -/
inductive State
  | splitPair | diagonal | nested | dead
  deriving DecidableEq

open State

abbrev Trace := Bool → Bool → Bool → Bool → Bool → Prop

/-- A coloring of edges agrees along both local passages. -/
def fit (t : Turn) (e f a b : Bool) : Prop :=
  match t with
  | .straight => e = a ∧ f = b
  | .cross => e = b ∧ f = a
  | .join => e = f ∧ a = b

/-- Add a vertex at the first two ports. The last bit tracks whether
any edge anywhere in the processed graph is marked. -/
def vertex (t : Turn) (r : Trace) : Trace := fun a b c d used =>
  ∃ e f old, r e f c d old ∧ fit t e f a b ∧ used = (old || a || b)

/-- A live state has exactly the colorings constant on its two strands. -/
def colors (s : State) : Trace := fun a b c d used =>
  used = (a || b || c || d) ∧
  match s with
  | splitPair => a = b ∧ c = d
  | diagonal => a = c ∧ b = d
  | nested => a = d ∧ b = c
  | dead => False

def Realizes (r : Trace) (s : State) : Prop :=
  match s with
  | dead => r false false false false true
  | _ => ∀ a b c d u, r a b c d u ↔ colors s a b c d u

def act (t : Turn) (s : State) : State :=
  match s, t with
  | dead, _ => dead
  | splitPair, .join => dead
  | _, .join => splitPair
  | diagonal, .cross => nested
  | nested, .cross => diagonal
  | _, _ => s

private lemma local_table (t : Turn) (s : State) (h : s ≠ dead) :
    Realizes (vertex t (colors s)) (act t s) := by
  cases t <;> cases s <;> try contradiction
  all_goals
    unfold Realizes vertex act colors fit
    simp only
    decide +kernel

private lemma exact_trace {s : State} {r : Trace} (h : Realizes r s) (hs : s ≠ dead) :
    r = colors s := by
  funext a b c d u
  apply propext
  cases s <;> first | contradiction | exact h a b c d u

private lemma add_vertex {s : State} {r : Trace} (h : Realizes r s) (t : Turn) :
    Realizes (vertex t r) (act t s) := by
  by_cases hs : s = dead
  · subst s
    cases t <;> exact ⟨false, false, true, h, ⟨rfl, rfl⟩, rfl⟩
  rw [exact_trace h hs]
  exact local_table t s hs

/-- Relabel so that the central vertex can act on the two middle ports. -/
def middle (r : Trace) : Trace := fun a b c d => r c b a d

def middleState : State → State
  | splitPair => nested
  | nested => splitPair
  | s => s

private lemma relabel {s : State} {r : Trace} (h : Realizes r s) :
    Realizes (middle r) (middleState s) := by
  by_cases hs : s = dead
  · subst s
    exact h
  rw [exact_trace h hs]
  cases s <;> try contradiction
  all_goals unfold Realizes middle middleState colors; simp only; decide +kernel

def exchange (r : Trace) : Trace := fun a b c d => r c d a b

private lemma swap_pairs {s : State} {r : Trace} (h : Realizes r s) :
    Realizes (exchange r) s := by
  by_cases hs : s = dead
  · subst s
    exact h
  rw [exact_trace h hs]
  cases s <;> try contradiction
  all_goals unfold Realizes exchange colors; simp only; decide +kernel

abbrev Block := Turn × Turn × Turn

/-- Process the central vertex, then the lower and upper vertices.
Degree-two vertices simply continue their wire. -/
def extend (t : Block) (r : Trace) : Trace :=
  let hub := middle (vertex t.1 (middle r))
  let lower := vertex t.2.1 hub
  exchange (vertex t.2.2 (exchange lower))

def advance (t : Block) (s : State) : State :=
  act t.2.2 (act t.2.1 (middleState (act t.1 (middleState s))))

private lemma advance_correct {s : State} {r : Trace} (h : Realizes r s) (t : Block) :
    Realizes (extend t r) (advance t s) :=
  swap_pairs (add_vertex (swap_pairs (add_vertex (relabel (add_vertex
    (relabel h) t.1)) t.2.1)) t.2.2)

def terminal (r : Trace) : Prop := ¬∃ b, r false b b false true

def accept : State → Bool
  | splitPair | diagonal => true
  | nested | dead => false

private lemma terminal_iff {s : State} {r : Trace} (h : Realizes r s) :
    terminal r ↔ accept s = true := by
  by_cases hs : s = dead
  · subst s
    exact iff_of_false (fun h' => h' ⟨false, h⟩) (by decide)
  rw [exact_trace h hs]
  cases s <;> try contradiction
  all_goals unfold terminal colors accept; simp only; decide +kernel


/-- Local equations on the actual edges of one strip segment.
The hub sees the two inner wires, in upper/lower order. -/
def blockPaint (t : Block) (r : Trace) : Trace := fun a b c d used =>
  ∃ e f g h k j old, r e f g h old ∧
    fit t.1 g f k j ∧ fit t.2.1 e j a b ∧ fit t.2.2 k h c d ∧
    used = (old || k || j || a || b || c || d)

private lemma block_eq (t : Block) (r : Trace) : blockPaint t r = extend t r := by
  funext a b c d u
  apply propext
  constructor
  · rintro ⟨e, f, g, h, k, j, old, hr, v, l, w, rfl⟩
    exact ⟨k, h, _, ⟨e, j, _, ⟨g, f, old, hr, v, rfl⟩, l, rfl⟩, w, rfl⟩
  · rintro ⟨k, h, _, ⟨e, j, _, ⟨g, f, old, hr, v, rfl⟩, l, rfl⟩, w, rfl⟩
    exact ⟨e, f, g, h, k, j, old, hr, v, l, w, rfl⟩

/-- The physical color constraints of a strip, independent of the small automaton. -/
def paint : (n : ℕ) → (Fin n → Block) → Trace → Trace
  | 0, _, r => r
  | n + 1, t, r => paint n (fun i => t i.succ) (blockPaint (t 0) r)

def run : (n : ℕ) → (Fin n → Block) → State → State
  | 0, _, s => s
  | n + 1, t, s => run n (fun i => t i.succ) (advance (t 0) s)

private lemma run_correct (n : ℕ) (t : Fin n → Block) {s : State} {r : Trace}
    (h : Realizes r s) : Realizes (paint n t r) (run n t s) := by
  induction n generalizing s r with
  | zero => exact h
  | succ n ih =>
    rw [paint, block_eq, run]
    exact ih _ (advance_correct h (t 0))

open scoped Classical in
/-- Count connected transition systems. The input is one less than the
OEIS index, since a strip of length one has no four-valent vertices. -/
noncomputable def paths (n : ℕ) : ℕ :=
  Fintype.card {t : Fin n → Block // terminal (paint n t (colors splitPair))}

private def ways (n : ℕ) (s : State) : ℕ :=
  ∑ t : Fin n → Block, if accept (run n t s) then 1 else 0

theorem paths_eq (n : ℕ) : paths n = ways n splitPair := by
  classical
  have h (t : Fin n → Block) :
      terminal (paint n t (colors splitPair)) ↔ accept (run n t splitPair) = true :=
    terminal_iff (run_correct n t (s := splitPair) (fun _ _ _ _ _ => Iff.rfl))
  unfold paths ways
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp [h]

private lemma zero (s : State) : ways 0 s = if accept s then 1 else 0 := by
  rw [ways, Fintype.sum_unique, run]

private lemma succ (n : ℕ) (s : State) :
    ways (n + 1) s = ∑ t : Block, ways n (advance t s) := by
  unfold ways
  rw [← Fintype.sum_prod_type' (fun (t : Block) (u : Fin n → Block) =>
    if accept (run n u (advance t s)) then (1 : ℕ) else 0)]
  symm
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Block))
  rintro ⟨t, u⟩
  simp [Fin.consEquiv, run]

private lemma turns (f : Turn → ℕ) :
    ∑ t, f t = f .straight + f .cross + f .join := by
  rw [show (Finset.univ : Finset Turn) = {.straight, .cross, .join} by rfl]
  simp [add_assoc]

private lemma transfer (s : State) (f : State → ℕ) :
    ∑ t : Block, f (advance t s) =
      match s with
      | splitPair | diagonal =>
        12 * f splitPair + 4 * f diagonal + 4 * f nested + 7 * f dead
      | nested => 8 * f splitPair + 4 * f diagonal + 4 * f nested + 11 * f dead
      | dead => 27 * f dead := by
  cases s <;> simp only [Fintype.sum_prod_type, turns, advance, middleState, act] <;> ring


private lemma dead_zero (n : ℕ) : ways n dead = 0 := by
  induction n with
  | zero => simp [zero, accept]
  | succ n ih => rw [succ, transfer dead (ways n), ih, Nat.mul_zero]

private lemma same (n : ℕ) : ways n diagonal = ways n splitPair := by
  cases n with
  | zero => simp [zero, accept]
  | succ n =>
    rw [succ, succ, transfer diagonal (ways n), transfer splitPair (ways n)]

/-- The two surviving row types give a transfer with trace 20 and determinant 16. -/
private lemma system (n : ℕ) :
    paths (n + 1) = 16 * paths n + 4 * ways n nested ∧
    ways (n + 1) nested = 12 * paths n + 4 * ways n nested := by
  simp only [paths_eq, succ, transfer splitPair (ways n), transfer nested (ways n),
    dead_zero, same]
  constructor <;> omega

theorem initial : paths 0 = 1 ∧ paths 1 = 16 := by
  have h : paths 0 = 1 := by simp [paths_eq, zero, accept]
  exact ⟨h, by rw [(system 0).1, h]; simp [zero, accept]⟩

/-- Robert Israel's recurrence, with subtraction moved to the left. -/
theorem recurrence (n : ℕ) :
    paths (n + 2) + 16 * paths n = 20 * paths (n + 1) := by
  rw [(system (n + 1)).1, (system n).2, (system n).1]
  ring

/-- The sequence divided by successive powers of four gives A004253. -/
def companion : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | n + 2 => 5 * companion (n + 1) - companion n

theorem factor (n : ℕ) : paths n = 4^n * companion n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [initial.1, companion]
  | one => simp [initial.2, companion]
  | more n h₀ h₁ =>
    have e := recurrence n
    rw [h₀, h₁, pow_succ] at e
    rw [companion, Nat.mul_sub, pow_succ, pow_succ]
    rw [show 4^n * 4 * 4 * (5 * companion (n + 1)) =
      20 * (4^n * 4 * companion (n + 1)) by ring,
      show 4^n * 4 * 4 * companion n = 16 * (4^n * companion n) by ring]
    omega


end Congo
