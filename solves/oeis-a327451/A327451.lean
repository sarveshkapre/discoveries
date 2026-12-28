import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Range
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases

/-!
# The sixteen additions in a decimal decade

Hans Havermann's prediction for OEIS A327451. The two preceding
terms determine whether the next step is an addition. A cutoff and a
list of exceptions record which values have already occurred.
-/

namespace DecimalRuns

abbrev Event := ℕ × ℕ

def shares (x y : ℕ) : Prop := ∃ d ∈ Nat.digits 10 x, d ∈ Nat.digits 10 y

def Used (a : ℕ → ℕ) (i v : ℕ) : Prop :=
  v = 0 ∨ ∃ j, 1 ≤ j ∧ j < i ∧ a j = v

def Adds (a : ℕ → ℕ) (i : ℕ) := ¬ shares (a (i - 2)) (a (i - 1))

/-- The original rule. Treat 0 as already used to implement positive mex. -/
structure Follows (a : ℕ → ℕ) : Prop where
  first : a 1 = 1
  second : a 2 = 2
  add : ∀ i, 3 ≤ i → Adds a i → a i = a (i - 2) + a (i - 1)
  mex : ∀ i, 3 ≤ i → ¬ Adds a i → IsLeast {v | ¬ Used a i v} (a i)

structure State where
  x : ℕ
  y : ℕ
  gap : ℕ
  extra : List ℕ
  deriving DecidableEq, Repr

def State.has (s : State) (v : ℕ) := v < s.gap ∨ v ∈ s.extra

structure Fits (a : ℕ → ℕ) (i : ℕ) (s : State) : Prop where
  lo : 3 ≤ i
  fst : a (i - 2) = s.x
  snd : a (i - 1) = s.y
  past : ∀ v, Used a i v ↔ s.has v

/-- Exact boundary states and *all* addition events on a half-open interval. -/
structure Run (i : ℕ) (s : State) (j : ℕ) (t : State) (events : List Event) : Prop where
  le : i ≤ j
  sound : ∀ {a}, Follows a → Fits a i s → Fits a j t ∧
    ∀ n v, (i ≤ n ∧ n < j ∧ Adds a n ∧ a n = v) ↔ (n, v) ∈ events

variable {i j k x y m b p q u v : ℕ} {s t r : State} {e f : List Event} {a : ℕ → ℕ}

private theorem same (i : ℕ) (s : State) : Run i s i s [] :=
  ⟨le_rfl, fun _ hs => ⟨hs, fun n v => by simp; omega⟩⟩

private theorem trans (h₁ : Run i s j t e) (h₂ : Run j t k r f) :
    Run i s k r (e ++ f) := by
  refine ⟨h₁.le.trans h₂.le, fun ha hs => ?_⟩
  obtain ⟨ht, he⟩ := h₁.sound ha hs
  obtain ⟨hr, hf⟩ := h₂.sound ha ht
  refine ⟨hr, fun n v => ?_⟩
  rw [List.mem_append, ← he, ← hf]
  by_cases h : n < j
  · simp [h, h.not_ge, h.trans_le h₂.le]
  · have le := Nat.le_of_not_lt h
    simp [h, le, h₁.le.trans le]

private theorem used_succ (hi : 3 ≤ i) (v : ℕ) :
    Used a (i + 1) v ↔ Used a i v ∨ v = a i := by
  constructor
  · rintro (h | ⟨j, hj, lt, rfl⟩)
    · exact .inl (.inl h)
    by_cases hj' : j = i
    · exact .inr (by rw [hj'])
    exact .inl (.inr ⟨j, hj, by omega, rfl⟩)
  · rintro ((h | ⟨j, hj, lt, eq⟩) | rfl)
    · exact .inl h
    · exact .inr ⟨j, hj, by omega, eq⟩
    · exact .inr ⟨i, by omega, by omega, rfl⟩

private theorem advance (hs : Fits a i s) (x : t.x = s.y) (y : t.y = a i)
    (past : ∀ w, t.has w ↔ s.has w ∨ w = t.y) : Fits a (i + 1) t := by
  have := hs.lo
  refine ⟨by omega, ?_, by simpa using y.symm, fun w => ?_⟩
  · rw [x, ← hs.snd, show i + 1 - 2=i - 1 by omega]
  rw [used_succ hs.lo, hs.past, past, y]

private theorem fill (h : shares s.x s.y) (free : s.gap ∉ s.extra)
    (hx : t.x = s.y) (hy : t.y = s.gap) (past : ∀ w, t.has w ↔ s.has w ∨ w = t.y) :
    Run i s (i + 1) t [] := by
  refine ⟨by omega, fun {a} ha hs => ?_⟩
  have hn : ¬ Adds a i := by simpa [Adds, hs.fst, hs.snd] using h
  have lo : IsLeast {v | ¬ Used a i v} s.gap := by
    simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq, hs.past, State.has]
    exact ⟨by simp [free], fun z hz => le_of_not_gt fun lt => hz (.inl lt)⟩
  have eq := (ha.mex i hs.lo hn).unique lo
  refine ⟨advance hs hx (hy.trans eq.symm) past, fun n v => ?_⟩
  simp only [List.not_mem_nil, iff_false]
  rintro ⟨ha, hb, h', _⟩
  have : n = i := by omega
  exact hn (this ▸ h')

private theorem plus (h : ¬ shares s.x s.y)
    (hx : t.x = s.y) (hy : t.y = s.x + s.y) (past : ∀ w, t.has w ↔ s.has w ∨ w = t.y) :
    Run i s (i + 1) t [(i, t.y)] := by
  refine ⟨by omega, fun {a} ha hs => ?_⟩
  have hn : Adds a i := by simpa [Adds, hs.fst, hs.snd] using h
  have eq : a i = t.y := by rw [ha.add i hs.lo hn, hs.fst, hs.snd, hy]
  refine ⟨advance hs hx eq.symm past, fun n v => ?_⟩
  simp only [List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨le, lt, _, e⟩
    have h' : n = i := by omega
    subst n
    exact ⟨rfl, e.symm.trans eq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨le_rfl, by omega, hn, eq⟩

private theorem frame (hx : t.x = s.x) (hy : t.y = s.y)
    (hu : ∀ w, t.has w ↔ s.has w) : Run i s i t [] := by
  refine ⟨le_rfl, fun ha hs => ⟨?_, fun n v => by simp; omega⟩⟩
  exact ⟨hs.lo, hx.symm ▸ hs.fst, hy.symm ▸ hs.snd, fun w => (hs.past w).trans (hu w).symm⟩

/-! ### Executing the exceptional initial segment -/

instance (x y : ℕ) : Decidable (shares x y) := by unfold shares; infer_instance

private def tick (s : State) : State :=
  if s.gap ∈ s.extra then { s with gap := s.gap + 1 }
  else if shares s.x s.y then ⟨s.y, s.gap, s.gap + 1, s.extra⟩
  else ⟨s.y, s.x + s.y, s.gap, (s.x + s.y) :: s.extra⟩

private def time (i : ℕ) (s : State) : ℕ := if s.gap ∈ s.extra then i else i + 1

private def event (i : ℕ) (s : State) : List Event :=
  if s.gap ∈ s.extra then []
  else if shares s.x s.y then [] else [(i, s.x + s.y)]

private theorem tick_sound (i : ℕ) (s : State) :
    Run i s (time i s) (tick s) (event i s) := by
  unfold time tick event
  split
  next h =>
    apply frame <;> try rfl
    intro w
    simp only [State.has]
    by_cases e : w = s.gap
    · simp [e, h]
    by_cases hw : w ∈ s.extra <;> simp [hw]; omega
  next h =>
    split
    next h' =>
      apply fill h' h rfl rfl
      intro w
      simp only [State.has]
      by_cases hw : w ∈ s.extra <;> simp [hw]; omega
    next h' =>
      apply plus h' rfl rfl
      intro w
      simp only [State.has, List.mem_cons]
      tauto

private structure Log where
  atIndex : ℕ
  state : State
  events : List Event
  deriving DecidableEq

private def execute : ℕ → ℕ → State → Log
  | 0, i, s => ⟨i, s,[]⟩
  | n + 1, i, s =>
    let rest := execute n (time i s) (tick s)
    { rest with events := event i s ++ rest.events }

private theorem execute_sound (n i : ℕ) (s : State) :
    Run i s (execute n i s).atIndex (execute n i s).state (execute n i s).events := by
  induction n generalizing i s with
  | zero => exact same i s
  | succ n ih => exact trans (tick_sound i s) (ih _ _)

private def initial : State := ⟨1, 2, 3,[]⟩

private theorem start (ha : Follows a) : Fits a 3 initial := by
  refine ⟨by decide, ha.first, ha.second, fun v => ?_⟩
  simp only [Used, State.has, initial, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | ⟨j, h, h', rfl⟩)
    · decide
    interval_cases j <;> simp [ha.first, ha.second]
  · intro h
    interval_cases v
    · exact Or.inl rfl
    · exact Or.inr ⟨1, by decide, by decide, ha.first⟩
    · exact Or.inr ⟨2, by decide, by decide, ha.second⟩

/-- The two terms at the boundary are 10b-2 and 10b. -/
def boundary (b : ℕ) : State :=
  ⟨10*b-2, 10*b, 10*b+1, [12*b-2, 12*b, 14*b-1, 15*b-1, 16*b, 18*b-2, 21*b-1]⟩

def events (b c : ℕ) : List Event :=
  [(10 * b + c + 9, 20 * b - 2), (20 * b + c + 3, 40 * b - 1), (20 * b + c + 4, 60 * b - 1),
   (20 * b + c + 6, 80 * b), (30 * b + c + 5, 60 * b - 1), (30 * b + c + 6, 90 * b - 1),
   (30 * b + c + 8, 120 * b), (40 * b + c + 7, 80 * b - 2), (40 * b + c + 8, 120 * b - 2),
   (50 * b + c + 9, 100 * b - 1), (50 * b + c + 10, 150 * b - 1), (60 * b + c + 10, 120 * b - 2),
   (60 * b + c + 11, 180 * b - 2), (70 * b + c + 12, 140 * b - 1), (70 * b + c + 13, 210 * b - 1),
   (80 * b + c + 13, 160 * b)]

/-- The first sixteen events after index 107. -/
def exceptions : List Event :=
  [(125, 198), (212, 399), (213, 599), (215, 800),
   (310, 599), (311, 899), (313, 1200), (411, 798),
   (412, 1198), (513, 999), (514, 1499), (614, 1198),
   (615, 1798), (715, 1399), (716, 2099), (815, 1600)]

private def firstLog : Log := execute 1057 3 initial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private theorem prefix_check :
    firstLog.atIndex = 1013 ∧ firstLog.state.x = 998 ∧ firstLog.state.y = 1000 ∧
    firstLog.state.gap = 1001 ∧
    ((firstLog.state.extra.filter (fun x => 1001 ≤ x)).toFinset =
      (boundary 100).extra.toFinset) ∧
    firstLog.events.length = 59 ∧
    (firstLog.events.filter (fun e => 108 ≤ e.1)) = exceptions ∧
    (firstLog.events.filter (fun e => e.1 ≤ 107)).length = 43 ∧
    (firstLog.events.filter (fun e => e.1 ≤ 107)).getLast? = some (107, 239) := by
  decide +kernel

private theorem before (ha : Follows a) :
    Fits a 1013 (boundary 100) ∧
    ∀ n v, (108 ≤ n ∧ n < 1013 ∧ Adds a n ∧ a n = v) ↔ (n, v) ∈ exceptions := by
  have h : Run 3 initial firstLog.atIndex firstLog.state firstLog.events :=
    execute_sound 1057 3 initial
  obtain ⟨hi, hx, hy, hm, he, _, hf, _⟩ := prefix_check
  rw [hi] at h
  obtain ⟨hs, hw⟩ := h.sound ha (start ha)
  refine ⟨⟨hs.lo, hs.fst.trans hx, hs.snd.trans hy, fun w => ?_⟩, fun n v => ?_⟩
  · rw [hs.past]
    unfold State.has
    rw [hm]
    change _ ↔ w < 1001 ∨ _
    by_cases hw : w < 1001
    · simp [hw]
    have mem := Finset.ext_iff.mp he w
    simp [Nat.le_of_not_lt hw] at mem
    rw [mem]
  · rw [← hf, List.mem_filter, ← hw]
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨le, rest⟩ => ⟨⟨by omega, rest⟩, le⟩, fun ⟨⟨_, rest⟩, le⟩ => ⟨le, rest⟩⟩

/-! ### Decimal lemmas -/

private theorem lead {d : ℕ} (hd : 0 < d) (hd' : d < 10) (k : ℕ)
    (h : d * 10^k ≤ x) (h' : x < (d + 1) * 10^k) : d ∈ Nat.digits 10 x := by
  induction k generalizing x with
  | zero =>
    rw [show x = d by simp at h h'; omega, Nat.digits_of_lt 10 d hd.ne' hd']
    simp
  | succ k ih =>
    have hx : x ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < d * 10^(k + 1)) h).ne'
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx]
    rw [pow_succ, ← mul_assoc] at h h'
    exact List.mem_cons_of_mem _ (ih ((Nat.le_div_iff_mul_le (by decide)).mpr h)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr h'))

private theorem common (d k : ℕ) (hd : 0 < d) (hd' : d < 10)
    (h : d * 10^k ≤ x) (h' : x < (d + 1) * 10^k)
    (g : d * 10^k ≤ y) (g' : y < (d + 1) * 10^k) : shares x y :=
  ⟨d, lead hd hd' k h h', lead hd hd' k g g'⟩

private theorem nines (u k d : ℕ) (hu : 1 < u) :
    d ∈ Nat.digits 10 (u * 10^(k + 1) - 1) ↔ d = 9 ∨ d ∈ Nat.digits 10 (u - 1) := by
  induction k with
  | zero =>
    have eq : u * 10^(0 + 1) - 1 = 9 + 10 * (u - 1) := by simp; omega
    rw [eq, Nat.digits_add 10 (by decide) 9 _ (by decide) (Or.inl (by decide)), List.mem_cons]
  | succ k ih =>
    have pos : 0 < u * 10^(k + 1) := by exact Nat.mul_pos (by omega) (by positivity)
    rw [pow_succ _ (k+1), ← mul_assoc, show u*10^(k+1)*10-1 = 9+10*(u*10^(k+1)-1) by omega,
      Nat.digits_add 10 (by decide) 9 _ (by decide) (Or.inl (by decide)), List.mem_cons, ih]
    exact or_self_left

/-- Replace the long middle run of zeros by one zero. -/
private theorem low (k u j : ℕ) (hu : 1 < u) (hj : j < 10) :
    (Nat.digits 10 (u * 10^(k + 2) + j)).toFinset = (Nat.digits 10 (u * 100 + j)).toFinset := by
  have aux (k : ℕ) : (Nat.digits 10 (u * 10^(k + 2) + j)).toFinset =
      insert j (insert 0 (Nat.digits 10 u).toFinset) := by
    rw [pow_succ _ (k + 1), ← mul_assoc, mul_comm _ 10, add_comm, mul_comm u,
      Nat.digits_add _ (by decide) _ _ hj (Or.inr (by positivity)),
      Nat.digits_base_pow_mul (by decide) (show 0 < u by omega)]
    ext d
    simp
  exact (aux k).trans (aux 0).symm

/-- Similarly for nines just below a multiple of the scale. -/
private theorem high (k u j : ℕ) (hu : 1 < u) (hj : 1 ≤ j) (hj' : j ≤ 9) :
    (Nat.digits 10 (u * 10^(k + 2) - j)).toFinset = (Nat.digits 10 (u * 100 - j)).toFinset := by
  have aux (k : ℕ) : (Nat.digits 10 (u * 10^(k + 2) - j)).toFinset =
      insert (10 - j) (insert 9 (Nat.digits 10 (u - 1)).toFinset) := by
    have pos : 0 < u * 10^(k + 1) := by exact Nat.mul_pos (by omega) (by positivity)
    rw [pow_succ _ (k+1), ← mul_assoc, show u*10^(k+1)*10-j = 10-j+10*(u*10^(k+1)-1) by omega,
      Nat.digits_add 10 (by decide) _ _ (by omega) (Or.inl (by omega))]
    ext d
    simp [nines u k d hu]
  exact (aux k).trans (aux 0).symm

/-! ### Short certificates for long runs of unused values -/

private theorem fresh (i : ℕ) {l : List ℕ} (h : shares x y) (free : m ∉ l) :
    Run i ⟨x, y, m, l⟩ (i + 1) ⟨y, m, m + 1, l⟩ [] := by
  apply fill <;> try rfl
  · exact h
  · exact free
  intro w
  simp only [State.has]
  by_cases hw : w ∈ l <;> simp [hw]; omega

private theorem streak (i m n : ℕ) (l : List ℕ) (h : shares x y) (h' : shares y m)
    (all : ∀ w, m ≤ w → w < m + n + 2 → w ∉ l)
    (commonDigit : ∀ w, m ≤ w → w < m + n → shares w (w + 1)) :
    Run i ⟨x, y, m, l⟩ (i + n + 2) ⟨m + n, m + n + 1, m + n + 2, l⟩ [] := by
  induction n with
  | zero =>
    exact trans (fresh i h (all _ le_rfl (by omega))) (fresh (i+1) h' (all _ (by omega) (by omega)))
  | succ n ih =>
    have hp := ih (fun w a b => all w a (by omega)) (fun w a b => commonDigit w a (by omega))
    exact trans hp (fresh _ (commonDigit _ (by omega) (by omega)) (all _ (by omega) (by omega)))

private theorem slide {l : List ℕ} (d k : ℕ) (hd : 0 < d) (hd' : d < 10)
    (len : m + 2 ≤ b) (endTime : i + b = j + m) (px : p + 2 = b) (py : q + 1 = b)
    (h : shares x y) (h' : shares y m) (lo : d * 10^k ≤ m) (hi : b ≤ (d + 1) * 10^k)
    (holes : ∀ w ∈ l, b ≤ w) :
    Run i ⟨x, y, m, l⟩ j ⟨p, q, b, l⟩ [] := by
  have h₁ : m + (b - m - 2) = p := by omega
  have h₂ : m + (b - m - 2) + 1 = q := by omega
  have h₃ : m + (b - m - 2) + 2 = b := by omega
  have h₄ : i + (b - m - 2) + 2 = j := by omega
  have g := streak i m (b - m - 2) l h h' (fun w _ lt e => by have := holes w e; omega)
    (fun w a c => common d k hd hd' (by omega) (by omega) (by omega) (by omega))
  rwa [h₄, h₃, h₂, h₁] at g

/-! ### Compose a decade from elementary transitions -/

private theorem put {r : List ℕ} (left : List ℕ) (h : ¬ shares x y)
    (hy : v = x + y) (tail : Run (i + 1) ⟨y, v, m, left ++ v::r⟩ j t e) :
    Run i ⟨x, y, m, left ++ r⟩ j t ((i, v) :: e) := by
  have step : Run i ⟨x, y, m, left ++ r⟩ (i + 1) ⟨y, v, m, left ++ v::r⟩ [(i, v)] := by
    apply plus
    · exact h
    · rfl
    · exact hy
    · intro w; simp only [State.has, List.mem_append, List.mem_cons]; tauto
  exact trans step tail

private theorem repeatSum {l : List ℕ} (h : ¬ shares x y) (hy : v = x + y)
    (he : v ∈ l) (tail : Run (i + 1) ⟨y, v, m, l⟩ j t e) :
    Run i ⟨x, y, m, l⟩ j t ((i, v) :: e) := by
  have step : Run i ⟨x, y, m, l⟩ (i + 1) ⟨y, v, m, l⟩ [(i, v)] := by
    apply plus
    · exact h
    · rfl
    · exact hy
    · intro w
      simp only [State.has]
      exact ⟨Or.inl, fun h => h.elim id fun eq => Or.inr (eq.symm ▸ he)⟩
  exact trans step tail

private theorem takeOne {l : List ℕ} (m' : ℕ) (inc : m' = m + 1) (h : shares x y) (free : m ∉ l)
    (tail : Run (i + 1) ⟨y, m, m', l⟩ j t e) : Run i ⟨x, y, m, l⟩ j t e := by
  subst m'
  exact trans (fresh i h free) tail

private theorem skipHead {l : List ℕ} {z : ℕ} (m' : ℕ) (eq : z = m) (inc : m' = m + 1)
    (tail : Run i ⟨x, y, m', l⟩ j t e) : Run i ⟨x, y, m, z::l⟩ j t e := by
  have step : Run i ⟨x, y, m, z::l⟩ i ⟨x, y, m', l⟩ [] := by
    apply frame <;> try rfl
    intro w
    simp only [State.has, List.mem_cons]
    by_cases hw : w ∈ l <;> simp [hw]; omega
  exact trans step tail

private theorem interval {l : List ℕ} (d k b p q o : ℕ)
    (hd : 0 < d) (hd' : d < 10) (len : m + 2 ≤ b) (endTime : i + b = o + m)
    (px : p + 2 = b) (py : q + 1 = b) (h : shares x y) (h' : shares y m)
    (lo : d * 10^k ≤ m) (hi : b ≤ (d + 1) * 10^k)
    (holes : ∀ w ∈ l, b ≤ w) (tail : Run o ⟨p, q, b, l⟩ j t e) :
    Run i ⟨x, y, m, l⟩ j t e :=
  trans (slide d k hd hd' len endTime px py h h' lo hi holes) tail

private theorem sigZero (k u : ℕ) (hu : 1 < u) :
    (Nat.digits 10 (u * 10^(k + 2))).toFinset = (Nat.digits 10 (u * 100)).toFinset :=
  low k u 0 hu (by decide)

private theorem shares_iff (x y : ℕ) :
    shares x y ↔ ∃ d ∈ (Nat.digits 10 x).toFinset, d ∈ (Nat.digits 10 y).toFinset := by
  simp [shares]

local macro "overlap" : tactic => `(tactic| (
  simp (disch := decide) only [shares_iff, high, low, sigZero]
  decide))

local macro "ordered" : tactic => `(tactic| (
  simp only [List.append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  omega))

/- Skip the entire stretch up to the next boundary or held value. -/
local macro "march" d:num k:term:max stop:term:max x:term:max y:term:max
    clock:term:max scale:ident : tactic => `(tactic| (
  refine interval $d $k $stop $x $y $clock (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by unfold $scale; overlap) (by unfold $scale; overlap)
    (by omega) (by omega) (by
      intro w hw
      simp only [List.append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      omega) ?_))

/- Each 'march' gives the common leading digit, its decimal place, the
exclusive stopping value, the last two outputs and the next clock reading.
A 'put' lists the held values smaller than the new sum. The script checks
all inequalities symbolically in the scale b and the index offset c. -/
private theorem part0 (k c : ℕ) :
    let b := 10^(k + 2)
    Run (10 * b + c + 9)
      ⟨10 * b - 2, 10 * b, 10 * b + 1,
       [12 * b - 2, 12 * b, 14 * b - 1, 15 * b - 1, 16 * b, 18 * b - 2, 21 * b - 1]⟩
      (15 * b + c + 5)
      ⟨15 * b - 3, 15 * b - 2, 15 * b,
       [16 * b, 18 * b - 2, 20 * b - 2, 21 * b - 1]⟩
      [(10 * b + c + 9, 20 * b - 2)] := by
  intro b
  have hb : 100 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k + 2 by omega)
  have hk : 10^(k + 3) = b * 10 := pow_succ _ (k + 2)
  refine put [12 * b - 2, 12 * b, 14 * b - 1, 15 * b - 1, 16 * b, 18 * b - 2]
    (by unfold b; overlap) (by omega) ?_
  march 1 (k + 3) (12 * b - 2) (12 * b - 4) (12 * b - 3) (12 * b + c + 7) b
  refine skipHead (12 * b - 1) (by omega) (by omega) ?_
  refine takeOne (12 * b) (by omega) (by unfold b; overlap) (by ordered) ?_
  refine skipHead (12 * b + 1) (by omega) (by omega) ?_
  march 1 (k + 3) (14 * b - 1) (14 * b - 3) (14 * b - 2) (14 * b + c + 6) b
  refine skipHead (14 * b) (by omega) (by omega) ?_
  march 1 (k + 3) (15 * b - 1) (15 * b - 3) (15 * b - 2) (15 * b + c + 5) b
  refine skipHead (15 * b) (by omega) (by omega) ?_
  exact same _ _

private theorem part1 (k c : ℕ) :
    let b := 10^(k + 2)
    Run (15 * b + c + 5)
      ⟨15 * b - 3, 15 * b - 2, 15 * b,
       [16 * b, 18 * b - 2, 20 * b - 2, 21 * b - 1]⟩
      (20 * b + c + 3)
      ⟨20 * b - 1, 20 * b, 20 * b + 1,
       [21 * b - 1]⟩
      [] := by
  intro b
  have hb : 100 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k + 2 by omega)
  have hk : 10^(k + 3) = b * 10 := pow_succ _ (k + 2)
  march 1 (k + 3) (16 * b) (16 * b - 2) (16 * b - 1) (16 * b + c + 5) b
  refine skipHead (16 * b + 1) (by omega) (by omega) ?_
  march 1 (k + 3) (18 * b - 2) (18 * b - 4) (18 * b - 3) (18 * b + c + 2) b
  refine skipHead (18 * b - 1) (by omega) (by omega) ?_
  march 1 (k + 3) (20 * b - 2) (20 * b - 4) (20 * b - 3) (20 * b + c + 1) b
  refine skipHead (20 * b - 1) (by omega) (by omega) ?_
  refine takeOne (20 * b) (by omega) (by unfold b; overlap) (by ordered) ?_
  refine takeOne (20 * b + 1) (by omega) (by unfold b; overlap) (by ordered) ?_
  exact same _ _

private theorem part2 (k c : ℕ) :
    let b := 10^(k + 2)
    Run (20 * b + c + 3)
      ⟨20 * b - 1, 20 * b, 20 * b + 1,
       [21 * b - 1]⟩
      (30 * b + c + 5)
      ⟨30 * b - 1, 30 * b, 30 * b + 1,
       [40 * b - 1, 60 * b - 1, 80 * b]⟩
      [(20 * b + c + 3, 40 * b - 1),
       (20 * b + c + 4, 60 * b - 1),
       (20 * b + c + 6, 80 * b)] := by
  intro b
  have hb : 100 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k + 2 by omega)
  have hk : 10^(k + 3) = b * 10 := pow_succ _ (k + 2)
  refine put [21 * b - 1] (by unfold b; overlap) (by omega) ?_
  refine put [21 * b - 1, 40 * b - 1] (by unfold b; overlap) (by omega) ?_
  refine takeOne (20 * b + 2) (by omega) (by unfold b; overlap) (by ordered) ?_
  refine put [21 * b - 1, 40 * b - 1, 60 * b - 1] (by unfold b; overlap) (by omega) ?_
  march 2 (k + 3) (21 * b - 1) (21 * b - 3) (21 * b - 2) (21 * b + c + 4) b
  refine skipHead (21 * b) (by omega) (by omega) ?_
  march 2 (k + 3) (30 * b) (30 * b - 2) (30 * b - 1) (30 * b + c + 4) b
  refine takeOne (30 * b + 1) (by omega) (by unfold b; overlap) (by ordered) ?_
  exact same _ _

private theorem part3 (k c : ℕ) :
    let b := 10^(k + 2)
    Run (30 * b + c + 5)
      ⟨30 * b - 1, 30 * b, 30 * b + 1,
       [40 * b - 1, 60 * b - 1, 80 * b]⟩
      (40 * b + c + 7)
      ⟨40 * b - 2, 40 * b, 40 * b + 1,
       [60 * b - 1, 80 * b, 90 * b - 1, 120 * b]⟩
      [(30 * b + c + 5, 60 * b - 1),
       (30 * b + c + 6, 90 * b - 1),
       (30 * b + c + 8, 120 * b)] := by
  intro b
  have hb : 100 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k + 2 by omega)
  have hk : 10^(k + 3) = b * 10 := pow_succ _ (k + 2)
  refine repeatSum (by unfold b; overlap) (by omega) (by simp) ?_
  refine put [40 * b - 1, 60 * b - 1, 80 * b] (by unfold b; overlap) (by omega) ?_
  refine takeOne (30 * b + 2) (by omega) (by unfold b; overlap) (by ordered) ?_
  refine put [40 * b - 1, 60 * b - 1, 80 * b, 90 * b - 1] (by unfold b; overlap) (by omega) ?_
  march 3 (k + 3) (40 * b - 1) (40 * b - 3) (40 * b - 2) (40 * b + c + 6) b
  refine skipHead (40 * b) (by omega) (by omega) ?_
  refine takeOne (40 * b + 1) (by omega) (by unfold b; overlap) (by ordered) ?_
  exact same _ _

private theorem part4 (k c : ℕ) :
    let b := 10^(k + 2)
    Run (40 * b + c + 7)
      ⟨40 * b - 2, 40 * b, 40 * b + 1,
       [60 * b - 1, 80 * b, 90 * b - 1, 120 * b]⟩
      (60 * b + c + 9)
      ⟨60 * b - 3, 60 * b - 2, 60 * b,
       [80 * b - 2, 80 * b, 90 * b - 1, 100 * b - 1, 120 * b - 2, 120 * b, 150 * b - 1]⟩
      [(40 * b + c + 7, 80 * b - 2),
       (40 * b + c + 8, 120 * b - 2),
       (50 * b + c + 9, 100 * b - 1),
       (50 * b + c + 10, 150 * b - 1)] := by
  intro b
  have hb : 100 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k + 2 by omega)
  have hk : 10^(k + 3) = b * 10 := pow_succ _ (k + 2)
  refine put [60 * b - 1] (by unfold b; overlap) (by omega) ?_
  refine put [60 * b - 1, 80 * b - 2, 80 * b, 90 * b - 1] (by unfold b; overlap) (by omega) ?_
  march 4 (k + 3) (50 * b) (50 * b - 2) (50 * b - 1) (50 * b + c + 8) b
  refine takeOne (50 * b + 1) (by omega) (by unfold b; overlap) (by ordered) ?_
  refine put [60 * b - 1, 80 * b - 2, 80 * b, 90 * b - 1] (by unfold b; overlap) (by omega) ?_
  refine put [60 * b - 1, 80 * b - 2, 80 * b, 90 * b - 1, 100 * b - 1, 120 * b - 2, 120 * b]
    (by unfold b; overlap) (by omega) ?_
  march 5 (k + 3) (60 * b - 1) (60 * b - 3) (60 * b - 2) (60 * b + c + 9) b
  refine skipHead (60 * b) (by omega) (by omega) ?_
  exact same _ _

private theorem part5 (k c : ℕ) :
    let b := 10^(k + 2)
    Run (60 * b + c + 9)
      ⟨60 * b - 3, 60 * b - 2, 60 * b,
       [80 * b - 2, 80 * b, 90 * b - 1, 100 * b - 1, 120 * b - 2, 120 * b, 150 * b - 1]⟩
      (80 * b + c + 11)
      ⟨80 * b - 4, 80 * b - 3, 80 * b - 2,
       [80 * b - 2, 80 * b, 90 * b - 1, 100 * b - 1, 120 * b - 2, 120 * b, 140 * b - 1,
        150 * b - 1, 180 * b - 2, 210 * b - 1]⟩
      [(60 * b + c + 10, 120 * b - 2),
       (60 * b + c + 11, 180 * b - 2),
       (70 * b + c + 12, 140 * b - 1),
       (70 * b + c + 13, 210 * b - 1)] := by
  intro b
  have hb : 100 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k + 2 by omega)
  have hk : 10^(k + 3) = b * 10 := pow_succ _ (k + 2)
  refine takeOne (60 * b + 1) (by omega) (by unfold b; overlap) (by ordered) ?_
  refine repeatSum (by unfold b; overlap) (by omega) (by simp) ?_
  refine put [80 * b - 2, 80 * b, 90 * b - 1, 100 * b - 1, 120 * b - 2, 120 * b, 150 * b - 1]
    (by unfold b; overlap) (by omega) ?_
  march 6 (k + 3) (70 * b) (70 * b - 2) (70 * b - 1) (70 * b + c + 11) b
  refine takeOne (70 * b + 1) (by omega) (by unfold b; overlap) (by ordered) ?_
  refine put [80 * b - 2, 80 * b, 90 * b - 1, 100 * b - 1, 120 * b - 2, 120 * b]
    (by unfold b; overlap) (by omega) ?_
  refine put [80 * b - 2, 80 * b, 90 * b - 1, 100 * b - 1, 120 * b - 2, 120 * b,
        140 * b - 1, 150 * b - 1, 180 * b - 2]
    (by unfold b; overlap) (by omega) ?_
  march 7 (k + 3) (80 * b - 2) (80 * b - 4) (80 * b - 3) (80 * b + c + 11) b
  exact same _ _

private theorem part6 (k c : ℕ) :
    let b := 10^(k + 2)
    Run (80 * b + c + 11)
      ⟨80 * b - 4, 80 * b - 3, 80 * b - 2,
       [80 * b - 2, 80 * b, 90 * b - 1, 100 * b - 1, 120 * b - 2, 120 * b, 140 * b - 1,
        150 * b - 1, 180 * b - 2, 210 * b - 1]⟩
      (100 * b + c + 11)
      ⟨100 * b - 2, 100 * b, 100 * b + 1,
       [120 * b - 2, 120 * b, 140 * b - 1, 150 * b - 1, 160 * b, 180 * b - 2, 210 * b - 1]⟩
      [(80 * b + c + 13, 160 * b)] := by
  intro b
  have hb : 100 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k + 2 by omega)
  have hk : 10^(k + 3) = b * 10 := pow_succ _ (k + 2)
  refine skipHead (80 * b - 1) (by omega) (by omega) ?_
  refine takeOne (80 * b) (by omega) (by unfold b; overlap) (by ordered) ?_
  refine skipHead (80 * b + 1) (by omega) (by omega) ?_
  refine takeOne (80 * b + 2) (by omega) (by unfold b; overlap) (by ordered) ?_
  refine put [90 * b - 1, 100 * b - 1, 120 * b - 2, 120 * b, 140 * b - 1, 150 * b - 1]
    (by unfold b; overlap) (by omega) ?_
  march 8 (k + 3) (90 * b - 1) (90 * b - 3) (90 * b - 2) (90 * b + c + 11) b
  refine skipHead (90 * b) (by omega) (by omega) ?_
  march 9 (k + 3) (100 * b - 1) (100 * b - 3) (100 * b - 2) (100 * b + c + 10) b
  refine skipHead (100 * b) (by omega) (by omega) ?_
  refine takeOne (100 * b + 1) (by omega) (by unfold b; overlap) (by ordered) ?_
  exact same _ _

/-- One decimal decade. The offset c increases by two for the next decade. -/
theorem decade (k c : ℕ) :
    let b := 10^(k + 2)
    Run (10 * b + c + 9) (boundary b) (100 * b + c + 11) (boundary (10 * b)) (events b c) := by
  intro b
  unfold boundary events
  simp only [← mul_assoc]
  refine trans (part0 k c) ?_
  refine trans (part1 k c) ?_
  refine trans (part2 k c) ?_
  refine trans (part3 k c) ?_
  refine trans (part4 k c) ?_
  refine trans (part5 k c) ?_
  exact part6 k c

/-! ### Align the cuts with powers of ten -/

def scale (k : ℕ) := 10^(k + 2)
def shift (k : ℕ) := 2 * k + 4
def cut (k : ℕ) := 10 * scale k + shift k + 9

private theorem scale_step (k : ℕ) : scale (k + 1) = 10 * scale k := by
  unfold scale
  exact pow_succ' _ _

private theorem shift_le (k : ℕ) : shift k + 9 ≤ scale k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [scale_step]
    unfold shift at *
    omega

private theorem decade_run (k : ℕ) :
    Run (cut k) (boundary (scale k)) (cut (k + 1)) (boundary (scale (k + 1)))
      (events (scale k) (shift k)) := by
  have eq : cut (k + 1) = 100 * scale k + shift k + 11 := by
    unfold cut
    rw [scale_step]
    unfold shift
    omega
  rw [eq, scale_step]
  exact decade k (shift k)

private theorem limits (k : ℕ) (he : (i, v) ∈ events (scale k) (shift k)) :
    cut k ≤ i ∧ i < 100 * scale k := by
  have h := shift_le k
  have h' : 4 ≤ shift k := by unfold shift; omega
  unfold cut
  simp only [events, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at he
  omega

private theorem aligned (ha : Follows a) (k : ℕ) :
    Fits a (cut k) (boundary (scale k)) ∧
    ∀ n, 10 * scale k ≤ n → n < cut k → ¬ Adds a n := by
  induction k with
  | zero =>
    obtain ⟨hs, he⟩ := before ha
    refine ⟨hs, fun n hn hn' add => ?_⟩
    change 1000 ≤ n at hn
    change n < 1013 at hn'
    have ht := (he n (a n)).mp ⟨by omega, hn', add, rfl⟩
    simp only [exceptions, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at ht
    omega
  | succ k ih =>
    obtain ⟨hs, he⟩ := (decade_run k).sound ha ih.1
    refine ⟨hs, fun n hn hn' add => ?_⟩
    rw [scale_step] at hn
    have h := shift_le k
    have lo : cut k ≤ n := by unfold cut; omega
    have ht := limits k ((he n (a n)).mp ⟨lo, hn', add, rfl⟩)
    omega

/-- The exceptional part of Havermann's table, including the quiet tail through 999. -/
theorem first_sixteen (ha : Follows a) (n v : ℕ) :
    (108 ≤ n ∧ n < 1000 ∧ Adds a n ∧ a n = v) ↔ (n, v) ∈ exceptions := by
  rw [← (before ha).2]
  have quiet : 1000 ≤ n → n < 1013 → ¬ Adds a n := (aligned ha 0).2 n
  constructor
  · exact fun h => ⟨h.1, by omega, h.2.2⟩
  · rintro ⟨le, lt, add, eq⟩
    exact ⟨le, lt_of_not_ge fun h => quiet h lt add, add, eq⟩

/-- For each k ≥ 0, exactly the indicated pairs (index, value) occur
as additions at the indices from 10^(k+3) through 10^(k+4)-1. -/
theorem pattern (ha : Follows a) (k n v : ℕ) :
    (10^(k + 3) ≤ n ∧ n < 10^(k + 4) ∧ Adds a n ∧ a n = v) ↔
      (n, v) ∈ events (10^(k + 2)) (2 * k + 4) := by
  obtain ⟨hs, quiet⟩ := aligned ha k
  obtain ⟨_, he⟩ := (decade_run k).sound ha hs
  have e₁ : 10^(k + 3) = 10 * scale k := pow_succ' _ _
  have e₂ : 10^(k + 4) = 100 * scale k := by rw [pow_succ' _ (k + 3), e₁]; omega
  rw [e₁, e₂]
  constructor
  · rintro ⟨le, lt, add, eq⟩
    apply (he n v).mp
    refine ⟨le_of_not_gt fun h => quiet n le h add, ?_, add, eq⟩
    unfold cut
    rw [scale_step]
    omega
  · intro h
    have lim := limits k h
    have e := (he n v).mpr h
    unfold cut at lim
    exact ⟨by omega, lim.2, e.2.2⟩

theorem sixteen (k : ℕ) :
    (events (scale k) (shift k)).length = 16 ∧
    ((events (scale k) (shift k)).map Prod.fst).Pairwise (· < ·) := by
  have h : 100 ≤ scale k := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ k + 2 by omega)
  refine ⟨rfl, ?_⟩
  simp [events, List.pairwise_cons]
  omega

/-! ### Realize the recursion on the natural numbers -/

private noncomputable def next (i : ℕ) (prev : ∀ j, j < i → ℕ) :=
  let history := fun j => if h : j < i then prev j h else 0
  if i < 3 then i
  else if shares (history (i - 2)) (history (i - 1)) then sInf {v | ¬ Used history i v}
  else history (i - 2) + history (i - 1)

noncomputable def sequence (i : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) i next

private theorem sequence_eq (i : ℕ) :
    sequence i = if i < 3 then i else
      if shares (sequence (i - 2)) (sequence (i - 1)) then sInf {v | ¬ Used sequence i v}
      else sequence (i - 2) + sequence (i - 1) := by
  let history (j : ℕ) := if j < i then sequence j else 0
  have eq : {v | ¬ Used history i v} = {v | ¬ Used sequence i v} := by
    ext v
    simp only [Set.mem_ofPred_eq, Used]
    apply not_congr
    apply or_congr_right
    constructor <;> rintro ⟨j, hj, lt, hv⟩ <;>
      exact ⟨j, hj, lt, by simpa [history, lt] using hv⟩
  unfold sequence
  rw [Nat.strongRecOn_eq]
  by_cases h : i < 3
  · simp [next, h]
  change (if i < 3 then i else
    if shares (history (i - 2)) (history (i - 1)) then sInf {v | ¬ Used history i v}
    else history (i - 2) + history (i - 1)) = _
  rw [eq]
  simp [history, sequence, show i - 2 < i by omega, show i - 1 < i by omega]
  rfl

theorem follows : Follows sequence := by
  constructor
  · rw [sequence_eq, if_pos (by decide)]
  · rw [sequence_eq, if_pos (by decide)]
  · intro i hi ha
    rw [sequence_eq, if_neg (by omega), if_neg ha]
  · intro i hi ha
    have h : shares (sequence (i - 2)) (sequence (i - 1)) := by simpa [Adds] using ha
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range i) sequence
      (Finset.nonempty_range_iff.mpr (by omega))
    have ne : {v | ¬ Used sequence i v}.Nonempty := by
      refine ⟨sequence j + 1, ?_⟩
      rintro (zero | ⟨l, _, lt, e⟩)
      · omega
      have := hj l (Finset.mem_range.mpr lt)
      omega
    rw [sequence_eq, if_neg (by omega), if_pos h]
    exact ⟨Nat.sInf_mem ne, fun _ hx => Nat.sInf_le hx⟩

end DecimalRuns
