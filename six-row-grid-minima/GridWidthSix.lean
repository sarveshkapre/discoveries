module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Int.Basic
public import GridWidthSixData

@[expose] public section

namespace GridWidthSix

abbrev State := Fin 504
abbrev Column := Fin 64

def moves (state : State) : List (ℕ × ℕ) := fastMoves state.val

def stepIn (row : List (ℕ × ℕ)) (column : Column) : Option State :=
  match row.find? (fun p => p.1 == column.val) with
  | none => none
  | some pair => if h : pair.2 < 504 then some ⟨pair.2, h⟩ else none

def step (state : State) (column : Column) : Option State := stepIn (moves state) column

def final (state : State) : Bool := (fastStates state.val).1.testBit 1

def price (column : Column) : ℕ := 6 - (BitVec.ofNat 6 column.val).cpop.toNat

def cost (word : List Column) : ℕ := (word.map price).sum

def walk (start : Option State) (word : List Column) : Option State :=
  word.foldl (fun state mask => state.bind (fun current => step current mask)) start

def accepted (word : List Column) : Prop :=
  ∃ target, walk (some 0) word = some target ∧ final target = true

instance (word : List Column) : Decidable (accepted word) := by
  unfold accepted
  infer_instance

theorem walk_append (start : Option State) (left right : List Column) :
    walk start (left ++ right) = walk (walk start left) right := by
  simp [walk, List.foldl_append]

theorem walk_nil (start : Option State) : walk start [] = start := rfl

theorem walk_one (start : Option State) (c : Column) :
    walk start [c] = start.bind (fun current => step current c) := rfl

theorem cost_append (left right : List Column) : cost (left ++ right) = cost left + cost right := by
  simp [cost]

def earlyLabel (n : ℕ) (s : State) : ℕ :=
  if n < 17 then fastEarly n s.val else 10000

def phaseLabel (r : ℕ) (s : State) : ℤ :=
  if r < 5 then fastPhase s.val r else 0

def potential (n : ℕ) (state : State) : ℤ :=
  if n < 16 then 5 * (earlyLabel n state : ℤ) - 2 * (n : ℤ)
  else phaseLabel (n % 5) state

def allMovesIn (row : List (ℕ × ℕ)) (p : Column → State → Bool) : Bool :=
  row.all fun pair =>
    if hc : pair.1 < 64 then
      if hs : pair.2 < 504 then p ⟨pair.1, hc⟩ ⟨pair.2, hs⟩ else false
    else false

def allMoves (state : State) (p : Column → State → Bool) : Bool := allMovesIn (moves state) p

private theorem use_allMovesIn {row : List (ℕ × ℕ)} {p : Column → State → Bool}
    {target : State} {mask : Column}
    (h : allMovesIn row p = true) (he : stepIn row mask = some target) : p mask target = true := by
  cases hFind : row.find? (fun pair => pair.1 == mask.val) with
  | none => simp [stepIn, hFind] at he
  | some pair =>
    have hp := List.mem_of_find?_eq_some hFind
    have hBool : (pair.1 == mask.val) = true :=
      List.find?_some (p := fun p : ℕ × ℕ => p.1 == mask.val) hFind
    have hm : pair.1 = mask.val := beq_iff_eq.mp hBool
    have hc : pair.1 < 64 := hm.symm ▸ mask.isLt
    simp only [stepIn, hFind] at he
    by_cases hs : pair.2 < 504
    · rw [dif_pos hs] at he
      have hv : pair.2 = target.val := congrArg Fin.val (Option.some.inj he)
      have hAll := List.all_eq_true.mp h pair hp
      have hEqC : (⟨pair.1, hc⟩ : Column) = mask := Fin.ext hm
      have hEqQ : (⟨pair.2, hs⟩ : State) = target := Fin.ext hv
      simpa only [dif_pos hc, dif_pos hs, hEqC, hEqQ] using hAll
    · rw [dif_neg hs] at he
      cases he

private theorem use_allMoves {p : Column → State → Bool} {source target : State} {mask : Column}
    (h : allMoves source p = true) (he : step source mask = some target) : p mask target = true :=
  use_allMovesIn (row := moves source) h he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem earlyEdgesChecked : ∀ n : Fin 16, ∀ s : State,
    allMoves s (fun mask q =>
      decide (earlyLabel (n.val + 1) q ≤ earlyLabel n.val s + price mask)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem phaseEdgesChecked : ∀ n : Fin 5, ∀ s : State,
    allMoves s (fun mask q =>
      decide (phaseLabel ((n.val + 1) % 5) q ≤ phaseLabel n.val s + 5 * (price mask : ℤ) - 2)) =
    true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem initialPhaseChecked : ∀ s : State,
    phaseLabel 1 s ≤ 5 * (earlyLabel 16 s : ℤ) - 32 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallTerminalChecked : ∀ n : Fin 15, ∀ s : State, final s = true →
    (smallMinima[n.val]?.getD 10000) ≤ earlyLabel (n.val + 1) s := by decide +kernel

set_option maxRecDepth 4096 in
private theorem phaseTerminalChecked : ∀ n : Fin 5, ∀ s : State, final s = true →
    10 - 2 * (n.val : ℤ) ≤ phaseLabel n.val s := by decide +kernel

private theorem stepPotential {n : ℕ} {s q : State} {m : Column} (he : step s m = some q) :
    potential (n + 1) q ≤ potential n s + 5 * (price m : ℤ) - 2 := by
  by_cases hn : n < 16
  · have hEarly : earlyLabel (n + 1) q ≤ earlyLabel n s + price m :=
      of_decide_eq_true (use_allMoves (earlyEdgesChecked ⟨n, hn⟩ s) he)
    by_cases hs : n + 1 < 16
    · simp only [potential, if_pos hn, if_pos hs]
      push_cast
      omega
    · have heq : n = 15 := by omega
      subst n
      simp only [potential, if_pos (show 15 < (16 : ℕ) by decide),
        if_neg (show ¬ 15 + 1 < (16 : ℕ) by decide)]
      have h := initialPhaseChecked q
      change earlyLabel 16 q ≤ earlyLabel 15 s + price m at hEarly
      change phaseLabel 1 q ≤ _
      omega
  · have hr : n % 5 < 5 := Nat.mod_lt _ (by decide)
    have hh := of_decide_eq_true (use_allMoves (phaseEdgesChecked ⟨n % 5, hr⟩ s) he)
    have hsucc : ¬ n + 1 < 16 := by omega
    have heq : (n % 5 + 1) % 5 = (n + 1) % 5 := by omega
    simp only [potential, if_neg hn, if_neg hsucc]
    rw [← heq]
    exact hh

set_option maxRecDepth 4096 in
private theorem walkPotential {start finish : State} {word : List Column}
    (h : walk (some start) word = some finish) (n : ℕ) :
    potential (n + word.length) finish ≤ potential n start + 5 * (cost word : ℤ) -
      2 * (word.length : ℤ) := by
  induction word generalizing n start finish with
  | nil =>
    have hsf : start = finish := Option.some.inj h
    subst finish
    simp [cost]
  | cons m rest ih =>
    change walk (step start m) rest = some finish at h
    cases hStep : step start m with
    | none =>
      have noInput (xs : List Column) : walk none xs = none := by
        induction xs with
        | nil => rfl
        | cons a t ht => exact ht
      rw [hStep, noInput] at h
      contradiction
    | some next =>
      rw [hStep] at h
      have hFirst := stepPotential (n := n) hStep
      have hRest := ih h (n + 1)
      have hLength : n + (m :: rest).length = n + 1 + rest.length := by simp; omega
      rw [hLength]
      simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at *
      push_cast at *
      omega

def predicted (n : ℕ) : ℕ :=
  if n < 16 then smallMinima[n - 1]?.getD 10000 else 2 * (n / 5) + 2

theorem lower_accepted {word : List Column} (hn : 2 ≤ word.length) (h : accepted word) :
    predicted word.length ≤ cost word := by
  rcases h with ⟨state, hEnd, hFinal⟩
  have hi := walkPotential hEnd 0
  have hZero : potential 0 0 = 0 := by decide +kernel
  rw [Nat.zero_add, hZero, zero_add] at hi
  by_cases hLen : word.length < 16
  · have he := smallTerminalChecked ⟨word.length - 1, by omega⟩ state hFinal
    have hsucc : word.length - 1 + 1 = word.length := by omega
    have eh : smallMinima[word.length - 1]?.getD 10000 ≤ earlyLabel word.length state := by
      simpa only [hsucc] using he
    simp only [potential, if_pos hLen] at hi
    simp only [predicted, if_pos hLen]
    omega
  · have hp := phaseTerminalChecked ⟨word.length % 5, Nat.mod_lt _ (by decide)⟩ state hFinal
    simp only [potential, if_neg hLen] at hi
    simp only [predicted, if_neg hLen]
    change 10 - 2 * ((word.length % 5 : ℕ) : ℤ) ≤ phaseLabel (word.length % 5) state at hp
    omega

def asWord (input : List ℕ) : List Column :=
  input.map fun n => ⟨n % 64, Nat.mod_lt _ (by decide)⟩

def earlyCase (n : Fin 14) : List Column :=
  asWord (earlyWitness[n.val + 1]?.getD [])

set_option maxRecDepth 4096 in
private theorem earlyWitnessChecked : ∀ i : Fin 14,
    (earlyCase i).length = i.val + 2 ∧
    cost (earlyCase i) = predicted (i.val + 2) ∧ accepted (earlyCase i) := by
  decide +kernel

def pumpCase (i : Fin 10) : List Column × List Column × List Column :=
  let word := pumps[i.val]?.getD ([], [], [])
  (asWord word.1, asWord word.2.1, asWord word.2.2)

def certifiedPump (i : Fin 10) : Prop :=
  let word := pumpCase i
  let pre := word.1
  let pump := word.2.1
  let suffix := word.2.2
  pre.length + suffix.length = i.val + 16 ∧
    pump.length = 10 ∧ cost pump = 4 ∧ cost pre + cost suffix = 2 * ((i.val + 16)/5) + 2 ∧
    ∃ s q, walk (some 0) pre = some s ∧ walk (some s) pump = some s ∧
      walk (some s) suffix = some q ∧ final q = true

instance (i : Fin 10) : Decidable (certifiedPump i) := by
  unfold certifiedPump
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem pumpWitnessChecked : ∀ i : Fin 10, certifiedPump i := by decide +kernel

def repeatWord (word : List Column) : ℕ → List Column
  | 0 => []
  | k + 1 => word ++ repeatWord word k

private theorem repeat_eq (word : List Column) (k : ℕ) :
    (repeatWord word k).length = word.length * k ∧ cost (repeatWord word k) = cost word * k := by
  induction k with
  | zero => simp [repeatWord, cost]
  | succ k ih => simp [repeatWord, cost_append, ih.1, ih.2, Nat.mul_succ, add_comm]

private theorem walkRepeat {s : State} {word : List Column}
    (hl : walk (some s) word = some s) (k : ℕ) :
    walk (some s) (repeatWord word k) = some s := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [repeatWord, walk_append, hl] using ih

theorem attained (n : ℕ) (hn : 2 ≤ n) :
    ∃ word : List Column, word.length = n ∧ cost word = predicted n ∧ accepted word := by
  by_cases h : n < 16
  · let i : Fin 14 := ⟨n - 2, by omega⟩
    have eq : i.val + 2 = n := by dsimp [i]; omega
    have he := earlyWitnessChecked i
    rw [eq] at he
    exact ⟨earlyCase i, he⟩
  · let i : Fin 10 := ⟨(n - 16) % 10, Nat.mod_lt _ (by decide)⟩
    let k := (n - 16) / 10
    have he : n = i.val + 16 + 10 * k := by dsimp [i, k]; omega
    have hc := pumpWitnessChecked i
    let word := pumpCase i
    rcases hc with ⟨hL, hPL, hPC, hC, s, q, hPre, hRepeat, hSuf, hFin⟩
    let result := word.1 ++ repeatWord word.2.1 k ++ word.2.2
    have hIteration := repeat_eq word.2.1 k
    refine ⟨result, ?_, ?_, q, ?_, hFin⟩
    · simp only [result, List.length_append, hIteration.1]
      dsimp [word] at *
      rw [hPL]
      omega
    · simp only [result, cost_append, hIteration.2, predicted, if_neg h]
      dsimp [word] at *
      rw [hPC]
      omega
    · simp only [result, walk_append]
      have hPr : walk (some 0) word.1 = some s := hPre
      have hRe : walk (some s) (repeatWord word.2.1 k) = some s := walkRepeat hRepeat k
      rw [hPr, hRe]
      exact hSuf

theorem width_six_eventual_minimum (n : ℕ) (hn : 16 ≤ n) :
    (∀ word : List Column, word.length = n → accepted word → 2 * (n / 5) + 2 ≤ cost word) ∧
      (∃ word : List Column, word.length = n ∧ cost word = 2 * (n / 5) + 2 ∧ accepted word) := by
  have heq : predicted n = 2 * (n / 5) + 2 := if_neg (Nat.not_lt.mpr hn)
  refine ⟨?_, ?_⟩
  · intro word hw ha
    have hm := lower_accepted (by omega : 2 ≤ word.length) ha
    rwa [hw, heq] at hm
  · simpa only [heq] using attained n (by omega)

#print axioms width_six_eventual_minimum

end GridWidthSix
