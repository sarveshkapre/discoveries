module

public import ListCNF
public import Mathlib.Data.Nat.Init

@[expose] public section

namespace RainbowTen.Rup


abbrev Lit := Nat × Bool
abbrev Clause := CNF.Clause Nat

def opposite (l : Lit) : Lit := (l.1,!l.2)

def litTrue (a : Nat → Bool) (l : Lit) : Prop := a l.1 = l.2

def known (a : Nat → Bool) (ls : Clause) : Prop := ∀ l ∈ ls, litTrue a l

theorem true_of_opposite {a : Nat → Bool} {l : Lit} (h : litTrue a (opposite l)) :
    ¬ litTrue a l := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [litTrue, opposite]

theorem opposite_of_false {a : Nat → Bool} {l : Lit} (h : ¬ litTrue a l) :
    litTrue a (opposite l) := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [litTrue, opposite]

theorem eval_iff (a : Nat → Bool) (c : Clause) :
    c.eval a = true ↔ ∃ l ∈ c, litTrue a l := by
  simp [CNF.Clause.eval, List.any_eq_true, litTrue]

/-- Each variable has two bits, one for each possible truth value. -/
def bitIndex (l : Lit) : Nat := 2 * l.1 + l.2.toNat

theorem bitIndex_injective : Function.Injective bitIndex := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c <;> simp [bitIndex] at h ⊢ <;> omega

/-- A unit clause adds one bit. This avoids scanning all previous units
for every literal at every propagation step during kernel reduction. -/
def addUnit (mask : Nat) (l : Lit) : Nat := mask ||| (1 <<< bitIndex l)

def encodeUnits : Clause → Nat
  | [] => 0
  | l :: ls => addUnit (encodeUnits ls) l

theorem test_addUnit (mask : Nat) (l x : Lit) :
    (addUnit mask l).testBit (bitIndex x) = true ↔
      mask.testBit (bitIndex x) = true ∨ l = x := by
  unfold addUnit
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    decide_eq_true_eq, bitIndex_injective.eq_iff]

theorem test_encodeUnits (ls : Clause) (x : Lit) :
    (encodeUnits ls).testBit (bitIndex x) = true ↔ x ∈ ls := by
  induction ls with
  | nil => simp [encodeUnits]
  | cons l ls ih =>
    rw [encodeUnits, test_addUnit, ih, List.mem_cons, or_comm, eq_comm (a := l)]

def maskSound (a : Nat → Bool) (mask : Nat) : Prop :=
  ∀ l, mask.testBit (bitIndex l) = true → litTrue a l

def remaining (units : Nat) (c : Clause) : Clause :=
  c.filter (fun l => !(units.testBit (bitIndex (opposite l))))

theorem remaining_true (a : Nat → Bool) {units : Nat} {c : Clause}
    (hu : maskSound a units) (hc : c.eval a = true) :
    (remaining units c).eval a = true := by
  obtain ⟨l,hl,hl'⟩ := (eval_iff a c).mp hc
  have hn : units.testBit (bitIndex (opposite l)) ≠ true := fun h => true_of_opposite (hu _ h) hl'
  exact (eval_iff a _).mpr ⟨l, List.mem_filter.mpr ⟨hl,by simpa using hn⟩,hl'⟩

/-- The kernel reduces arrays through lists. Save the suffix at each block
boundary so repeated literal lookups do not scan the entire prefix. -/
def suffixes {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => []
  | n + 1 => xs :: suffixes (xs.drop 32) n

private theorem suffixes_get {α : Type} (xs : List α) (n q : Nat) (hq : q < n) :
    (suffixes xs n)[q]? = some (xs.drop (32 * q)) := by
  induction n generalizing xs q with
  | zero => omega
  | succ n ih =>
    cases q with
    | zero => simp [suffixes]
    | succ q =>
      simp only [suffixes, List.getElem?_cons_succ]
      rw [ih _ _ (by omega), List.drop_drop, Nat.mul_succ, Nat.add_comm 32]

def lookup {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : α :=
  let table := suffixes xs.toList (xs.size / 32 + 1)
  (((table[i / 32]?).getD [])[i % 32]?).getD default

theorem lookup_eq {α : Type} [Inhabited α] (xs : Array α) (i : Nat) :
    lookup xs i = xs[i]! := by
  dsimp only [lookup]
  by_cases hi : i < xs.size
  · rw [suffixes_get _ _ _ (by omega)]
    simp only [Option.getD_some, List.getElem?_drop, Nat.div_add_mod, Array.getElem?_toList]
    rw [getElem?_pos xs i hi, getElem!_pos xs i hi]
    rfl
  · rw [getElem!_neg xs i hi]
    by_cases h : i / 32 < xs.size / 32 + 1
    · rw [suffixes_get _ _ _ h]
      simp only [Option.getD_some, List.getElem?_drop, Nat.div_add_mod, Array.getElem?_toList]
      rw [getElem?_neg xs i hi]
      rfl
    · have len {β : Type} (ys : List β) (n : Nat) : (suffixes ys n).length = n := by
        induction n generalizing ys with
        | zero => rfl
        | succ n ih => simp [suffixes, ih]
      have he : (suffixes xs.toList (xs.size / 32 + 1))[i / 32]? = none :=
        List.getElem?_eq_none (by rw [len]; omega)
      rw [he]
      simp


def propagate (clauses : Array Clause) (current : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | i :: rest, units =>
    if i < current then
      match remaining units (lookup clauses i) with
      | [] => true
      | [l] => propagate clauses current rest (addUnit units l)
      | _ => false
    else false

theorem propagate_sound (a : Nat → Bool) (clauses : Array Clause) (current : Nat)
    (hs : ∀ i < current, (clauses[i]!).eval a = true) (hints : List Nat)
    (units : Nat) (hk : maskSound a units) (h : propagate clauses current hints units = true) :
    False := by
  induction hints generalizing units with
  | nil => simp [propagate] at h
  | cons i rest ih =>
    simp only [propagate] at h
    split at h
    next hi =>
      have hh := remaining_true a hk (hs i hi)
      rw [← lookup_eq] at hh
      split at h
      next he => simp [he] at hh
      next l he =>
        have hli : litTrue a l := by
          rw [he,eval_iff] at hh
          simpa using hh
        apply ih (addUnit units l) _ h
        intro x hx
        rcases (test_addUnit units l x).mp hx with h' | rfl
        · exact hk x h'
        · exact hli
      next => simp at h
    next => simp at h

def checkStep (cs : Array Clause) (i : Nat) (hints : List Nat) : Bool :=
  propagate cs i hints (encodeUnits ((lookup cs i).map opposite))

theorem step_sound (a : Nat → Bool) (cs : Array Clause) (i : Nat)
    (hs : ∀ j < i, (cs[j]!).eval a = true)
    (hints : List Nat) (hc : checkStep cs i hints = true) :
    (cs[i]!).eval a = true := by
  by_contra hn
  have hu : known a ((cs[i]!).map opposite) := by
    intro l hl
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp hl
    apply opposite_of_false
    intro hf
    exact hn ((eval_iff a _).mpr ⟨l',hl',hf⟩)
  rw [checkStep, lookup_eq] at hc
  apply propagate_sound a _ _ hs hints _ _ hc
  exact fun l hl => hu l ((test_encodeUnits _ _).mp hl)

structure Receipt where
  target : Clause
  hints : List Nat
  deriving Inhabited

def appended (base : CNF Nat) (steps : Array Receipt) : Array Clause :=
  base.clauses ++ steps.map (·.target)

private theorem appended_asList (base : CNF Nat) (steps : Array Receipt) :
    appended base steps = (base.clauses.toList ++ steps.toList.map Receipt.target).toArray := by
  simp [appended]

/-- Check the receipt against exactly the original clauses followed by the
derived targets. Mapping lists avoids repeated array traversal in the kernel. -/
def checked (base : CNF Nat) (steps : Array Receipt) : Bool :=
  let cs := (base.clauses.toList ++ steps.toList.map Receipt.target).toArray
  decide (0 < steps.size) && (steps[steps.size - 1]!).target.isEmpty &&
    (List.range steps.size).all (fun i => checkStep cs (base.clauses.size + i) (lookup steps i).hints)

private theorem bang_pos {α : Type*} [Inhabited α] (cs : Array α)
    (i : Nat) (h : i < cs.size) : cs[i]! = cs[i] :=
  getElem!_pos cs i h

theorem checked_sound (base : CNF Nat) (steps : Array Receipt) (hc : checked base steps = true) :
    base.Unsat := by
  intro a
  apply Bool.eq_false_iff.mpr
  intro hs
  have hs' (i : Nat) (hi : i < base.clauses.size) : (base.clauses[i]!).eval a = true := by
    have hall := Array.all_eq_true.mp hs i hi
    simpa only [bang_pos base.clauses i hi] using hall
  have hpart := hc
  simp only [checked, ← appended_asList, lookup_eq, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hpart
  obtain ⟨⟨hnonempty,hlast⟩,hsteps⟩ := hpart
  let cs := appended base steps
  have alls (i : Nat) (hi : i < cs.size) : (cs[i]!).eval a = true := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hbase : i < base.clauses.size
      · have hk : cs[i]! = base.clauses[i]! := by
          rw [bang_pos cs i hi, bang_pos base.clauses i hbase]
          exact Array.getElem_append_left hbase
        rw [hk]
        exact hs' i hbase
      · let k := i - base.clauses.size
        have hk : k < steps.size := by
          simp only [cs,appended,Array.size_append,Array.size_map] at hi
          omega
        have hi' : base.clauses.size + k = i := by omega
        have hcheck := List.all_eq_true.mp hsteps k (List.mem_range.mpr hk)
        rw [hi'] at hcheck
        exact step_sound a cs i (fun j hj => ih j hj (Nat.lt_trans hj hi)) _ hcheck
  have hi : base.clauses.size + (steps.size - 1) < cs.size := by
    simp only [cs,appended,Array.size_append,Array.size_map]
    omega
  have endEmpty : cs[base.clauses.size + (steps.size - 1)]! = [] := by
    have hi' : steps.size - 1 < steps.size := by omega
    have k : base.clauses.size ≤ base.clauses.size + (steps.size - 1) := by omega
    have hiF : base.clauses.size + (steps.size - 1) <
        (base.clauses ++ steps.map (·.target)).size := hi
    rw [bang_pos cs (base.clauses.size + (steps.size - 1)) hi]
    change (base.clauses ++ steps.map (·.target))[base.clauses.size + (steps.size - 1)]'hiF = []
    rw [Array.getElem_append_right k]
    simpa only [Nat.add_sub_cancel_left, Array.getElem_map, bang_pos steps (steps.size - 1) hi']
      using hlast
  have hz := alls _ hi
  simp [endEmpty] at hz

#print axioms checked_sound

end RainbowTen.Rup
