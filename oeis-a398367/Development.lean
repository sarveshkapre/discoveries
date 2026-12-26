module

public import ProblemData
-- Sarvesh Kapre, 2026. Licensed under the Apache License, Version 2.0.
-- Lean 4.36 module port of a separately authored proof. The proposition replaces the reference to the upstream placeholder.
public import Mathlib

@[expose] public section

namespace OMA.S_oeis_a398367

theorem next_size (s : State) : (step s).next.cells.size = s.cells.size + 1 := by
  simp [step]

theorem written_positive (s : State) : 0 < (step s).value := by
  simp [step]

def initialWraps (n : ℕ) : List ℕ :=
  let writes := (trace n).2
  (List.range n).filterMap fun i => if writes[i]!.crossed then some (i + 1) else none

def initialValues (n : ℕ) : List ℕ := ((trace n).2.map Write.value).toList

def oneWrites (n first last : ℕ) : ℕ :=
  let writes := (trace n).2
  ((List.range' (first - 1) (last + 1 - first)).filter fun i => writes[i]!.value = 1).length

theorem source_prefix : initialValues 20 =
    [1, 1, 2, 1, 2, 1, 1, 1, 2, 3, 1, 1, 1, 2, 2, 3, 1, 1, 1, 1] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem seed_wraps : initialWraps 344 = [1, 3, 5, 10, 16, 27, 46, 76, 126, 208, 344] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem seed_lengths :
    oneWrites 208 127 208 = 49 ∧ oneWrites 344 209 344 = 82 := by
  decide +kernel


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

/-- Increasing distance into a block, measured from a fixed point at its right. -/
def trajectory (stride : ℕ → ℕ) (first : ℕ) : ℕ → ℕ
  | 0 => first
  | n + 1 => trajectory stride first n + stride (trajectory stride first n)

theorem trajectory_strictMono {stride : ℕ → ℕ} (hstride : ∀ x, 0 < stride x) (first : ℕ) :
    StrictMono (trajectory stride first) :=
  strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (hstride (trajectory stride first n))

/-- On a filled class the increment is `m + 1`. On an unfilled class it is `m`. -/
def residueStride (m : ℕ) (high : Finset ℕ) (d : ℕ) : ℕ :=
  if d % m ∈ high then m + 1 else m

private theorem residueStride_pos {m : ℕ} (hm : 0 < m) (high : Finset ℕ) (d : ℕ) :
    0 < residueStride m high d := by
  unfold residueStride
  split <;> omega

private theorem fixed_step_before_hit {m first k : ℕ} {high : Finset ℕ}
    (h : ∀ j < k, trajectory (residueStride m high) first j % m ∈ high) :
    trajectory (residueStride m high) first k = first + k * (m + 1) := by
  induction k with
  | zero => simp [trajectory]
  | succ k ih =>
    have hprev := ih (fun j hj => h j (by omega))
    rw [trajectory, residueStride, if_pos (h k (by omega)), hprev, Nat.add_mul]
    omega

private theorem hits_unfilled_class {m : ℕ} (hm : 0 < m) (high : Finset ℕ) (first : ℕ)
    (hproper : ∃ r < m, r ∉ high) :
    ∃ j < m, trajectory (residueStride m high) first j % m ∉ high := by
  obtain ⟨r, hr, hlow⟩ := hproper
  by_contra! hall
  let j := (r + m - first % m) % m
  have hj : j < m := Nat.mod_lt _ hm
  have hj' : trajectory (residueStride m high) first j = first + j * (m + 1) :=
    fixed_step_before_hit fun i hi => hall i (hi.trans hj)
  have hclass : (first + j * (m + 1)) % m = r := by
    have hms : first % m + (r + m - first % m) = r + m := by
      have hmod := Nat.mod_lt first hm
      omega
    rw [Nat.mul_add, Nat.mul_one, show first + (j * m + j) = first + j + j * m by omega,
      Nat.add_mul_mod_self_right, show j = (r + m - first % m) % m by rfl,
      Nat.add_mod_mod, ← Nat.mod_add_mod first m,
      hms, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  exact hlow (by simpa only [hj', hclass] using hall j hj)

private theorem fixed_step_after_hit {m first j : ℕ} {high : Finset ℕ}
    (h : trajectory (residueStride m high) first j % m ∉ high) (i : ℕ) :
    trajectory (residueStride m high) first (j + i) =
      trajectory (residueStride m high) first j + i * m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_succ, trajectory, residueStride, ih, Nat.add_mul_mod_self_right, if_neg h, Nat.add_mul]
    omega

/-- Beyond a bounded entry region, the walk visits one complete unfilled class. -/
theorem visits_one_class {m : ℕ} (hm : 0 < m) (high : Finset ℕ) (first : ℕ)
    (hproper : ∃ r < m, r ∉ high) :
    ∃ r < m, r ∉ high ∧ ∀ d, first + m * m ≤ d →
      ((∃ n, trajectory (residueStride m high) first n = d) ↔ d % m = r) := by
  let path := trajectory (residueStride m high) first
  have hh : ∃ j, path j % m ∉ high := by
    obtain ⟨i, _, hi⟩ := hits_unfilled_class hm high first hproper
    exact ⟨i, hi⟩
  let j := Nat.find hh
  have hjlow : path j % m ∉ high := Nat.find_spec hh
  have hj : j < m := by
    obtain ⟨i, hi, hi'⟩ := hits_unfilled_class hm high first hproper
    exact (Nat.find_min' hh hi').trans_lt hi
  have hjdist : path j = first + j * (m + 1) :=
    fixed_step_before_hit fun i hi => by
      by_contra h
      exact Nat.find_min hh hi h
  have hbound : path j ≤ first + m * m := by
    have hmul := Nat.mul_le_mul_right (m + 1) (show j + 1 ≤ m by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add m m 1, Nat.mul_one] at hmul
    rw [hjdist]
    omega
  have hmono := trajectory_strictMono (residueStride_pos hm high) first
  refine ⟨path j % m, Nat.mod_lt _ hm, hjlow, fun d hd => ?_⟩
  constructor
  · rintro ⟨n, hn⟩
    change path n = d at hn
    have hnj : j ≤ n := by
      by_contra h
      have hc := hmono (show n < j by omega)
      change path n < path j at hc
      omega
    have he := fixed_step_after_hit hjlow (n - j)
    rw [show j + (n - j) = n by omega] at he
    change path n = path j + (n - j) * m at he
    rw [← hn, he, Nat.add_mul_mod_self_right]
  · intro hdmod
    have hjd := hbound.trans hd
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hjd).mp hdmod.symm
    refine ⟨j + i, ?_⟩
    rw [fixed_step_after_hit hjlow]
    change path j + i * m = d
    rw [Nat.mul_comm i m, ← hi]
    omega

private theorem trajectory_agrees_below {a b : ℕ → ℕ} {first limit : ℕ}
    (ha : ∀ x, 0 < a x)
    (hab : ∀ x, first ≤ x → x ≤ limit → a x = b x) {n : ℕ}
    (hn : trajectory a first n ≤ limit) : trajectory a first n = trajectory b first n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmono := (trajectory_strictMono ha first).monotone
    have hnprev := (hmono (Nat.le_succ n)).trans hn
    have hstart : first ≤ trajectory a first n := hmono (Nat.zero_le n)
    rw [trajectory, hab _ hstart hnprev, ih hnprev, trajectory]

/-- The selected residue class also describes a finite block. The stride
outside the profiled interval can be arbitrary and positive. -/
theorem visits_one_class_on_interval {m first limit : ℕ} (hm : 0 < m)
    (high : Finset ℕ) (actual : ℕ → ℕ) (ha : ∀ x, 0 < actual x)
    (hproper : ∃ r < m, r ∉ high)
    (hab : ∀ x, first ≤ x → x ≤ limit → actual x = residueStride m high x) :
    ∃ r < m, r ∉ high ∧ ∀ d, first + m * m ≤ d → d ≤ limit →
      ((∃ n, trajectory actual first n = d) ↔ d % m = r) := by
  obtain ⟨r, hr, hrs, h⟩ := visits_one_class hm high first hproper
  refine ⟨r, hr, hrs, fun d hd hdl => ?_⟩
  rw [← h d hd]
  constructor
  · rintro ⟨n, hn⟩
    have he := trajectory_agrees_below ha hab (hn ▸ hdl)
    exact ⟨n, he.symm.trans hn⟩
  · rintro ⟨n, hn⟩
    have he := trajectory_agrees_below (residueStride_pos hm high)
      (fun x hx hy => (hab x hx hy).symm) (hn ▸ hdl)
    exact ⟨n, he.symm.trans hn⟩


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

def State.Valid (s : State) : Prop :=
  s.position < s.cells.size ∧ ∀ i < s.cells.size, s.cells[i]! < s.cells.size

private theorem pushed_value (cells : Array ℕ) {i : ℕ} (hi : i < cells.size) :
    (cells.push 0)[i]! = cells[i]! := by
  simp only [getElem!_def, Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

theorem step_value {s : State} (h : s.Valid) : (step s).value = s.cells[s.position]! + 1 := by
  simp only [step, pushed_value s.cells h.1]

theorem step_cells {s : State} (h : s.Valid) {i : ℕ} (hi : i ≤ s.cells.size) :
    (step s).next.cells[i]! =
      if i = s.position then s.cells[i]! + 1 else if i = s.cells.size then 0 else s.cells[i]! := by
  change ((s.cells.push 0).set! s.position ((s.cells.push 0)[s.position]! + 1))[i]! = _
  by_cases hp : i = s.position
  · subst i
    rw [Array.getElem!_set!_self _ _ _ (by simpa using h.1.trans (Nat.lt_succ_self _)),
      pushed_value s.cells h.1, if_pos rfl]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hp), if_neg hp]
    by_cases hend : i = s.cells.size
    · subst i
      simp
    · rw [if_neg hend, pushed_value s.cells (by omega)]

theorem step_value_le_size {s : State} (h : s.Valid) : (step s).value ≤ s.cells.size := by
  rw [step_value h]
  exact h.2 _ h.1

private theorem step_position_expr (s : State) :
    (step s).next.position =
      (((s.position : ℤ) - (step s).value) % ((s.cells.size + 1 : ℕ) : ℤ)).toNat := by
  simp only [step, Array.size_set!, Array.size_push]

theorem next_valid {s : State} (h : s.Valid) : (step s).next.Valid := by
  have hp : 0 < s.cells.size + 1 := by omega
  constructor
  · rw [step_position_expr, next_size, Int.toNat_lt' hp]
    exact Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  · intro i hi
    rw [next_size] at hi ⊢
    rw [step_cells h (by omega : i ≤ s.cells.size)]
    split
    · rename_i he
      exact Nat.succ_lt_succ (h.2 i (by rw [he]; exact h.1))
    · split
      · omega
      · exact (h.2 i (by omega)).trans (Nat.lt_succ_self _)

theorem trace_valid (n : ℕ) : (trace n).1.Valid := by
  induction n with
  | zero =>
    constructor
    · decide
    · intro i hi
      have h : i = 0 := by change i < 1 at hi; omega
      subst i
      decide
  | succ n ih => exact next_valid ih

theorem next_position_without_crossing {s : State} (h : s.Valid)
    (hn : (step s).value ≤ s.position) :
    (step s).next.position = s.position - (step s).value := by
  rw [step_position_expr, Int.emod_eq_of_lt]
  · omega
  · omega
  · have hp := h.1
    omega

theorem next_position_after_crossing {s : State} (h : s.Valid)
    (hw : s.position < (step s).value) :
    (step s).next.position = s.cells.size + 1 - ((step s).value - s.position) := by
  rw [step_position_expr]
  have hval := step_value_le_size h
  have he : ((s.position : ℤ) - (step s).value) % ((s.cells.size + 1 : ℕ) : ℤ) =
      (s.position : ℤ) - (step s).value + ((s.cells.size + 1 : ℕ) : ℤ) := by
    rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> omega
  rw [he]
  omega

/-- Until a gate crossing, the position strictly decreases and all cells
ahead of the new position retain their old values. -/
theorem descending_step {s : State} (h : s.Valid) (hn : (step s).value ≤ s.position) :
    (step s).next.position < s.position ∧
      ∀ i ≤ (step s).next.position, (step s).next.cells[i]! = s.cells[i]! := by
  have he := next_position_without_crossing h hn
  have hv := written_positive s
  have hp : (step s).next.position < s.position := by omega
  refine ⟨hp, fun i hi => ?_⟩
  have hs := h.1
  rw [step_cells h (by omega : i ≤ s.cells.size), if_neg (by omega : i ≠ s.position),
    if_neg (by omega : i ≠ s.cells.size)]

def advance (s : State) : ℕ → State
  | 0 => s
  | n + 1 => (step (advance s n)).next

theorem advance_valid {s : State} (h : s.Valid) (n : ℕ) : (advance s n).Valid := by
  induction n with
  | zero => exact h
  | succ n ih => exact next_valid ih

theorem advance_size (s : State) (n : ℕ) : (advance s n).cells.size = s.cells.size + n := by
  induction n with
  | zero => simp [advance]
  | succ n ih => rw [advance, next_size, ih, Nat.add_assoc]

/-- The array before a pass already determines the unwrapped path. -/
def passStride (s : State) (d : ℕ) : ℕ := s.cells[s.position - d]! + 1

def passPath (s : State) : ℕ → ℕ := trajectory (passStride s) 0

theorem passPath_strictMono (s : State) : StrictMono (passPath s) :=
  trajectory_strictMono (fun d => Nat.zero_lt_succ (s.cells[s.position - d]!)) 0

theorem pass_prefix {s : State} (h : s.Valid) (n : ℕ) (hn : passPath s n ≤ s.position) :
    (advance s n).position = s.position - passPath s n ∧
      ∀ i ≤ (advance s n).position, (advance s n).cells[i]! = s.cells[i]! := by
  induction n with
  | zero => simp [advance, passPath, trajectory]
  | succ n ih =>
    have hprev := (passPath_strictMono s (Nat.lt_succ_self n)).le.trans hn
    obtain ⟨hpos, hcells⟩ := ih hprev
    have hv := advance_valid h n
    have hwrite : (step (advance s n)).value = passStride s (passPath s n) := by
      rw [step_value hv, hcells _ le_rfl, hpos]
      rfl
    change passPath s n + passStride s (passPath s n) ≤ s.position at hn
    have hnowrap : (step (advance s n)).value ≤ (advance s n).position := by
      rw [hwrite, hpos]
      omega
    obtain ⟨hdesc, heq⟩ := descending_step hv hnowrap
    constructor
    · rw [advance, next_position_without_crossing hv hnowrap, hpos, hwrite]
      change s.position - passPath s n - passStride s (passPath s n) =
        s.position - (passPath s n + passStride s (passPath s n))
      omega
    · intro i hi
      exact (heq i hi).trans (hcells i (hi.trans hdesc.le))

theorem pass_crossing_iff {s : State} (h : s.Valid) (n : ℕ)
    (hn : passPath s n ≤ s.position) :
    (step (advance s n)).crossed = true ↔ s.position < passPath s (n + 1) := by
  obtain ⟨hpos, hcells⟩ := pass_prefix h n hn
  have hwrite := step_value (advance_valid h n)
  rw [hcells _ le_rfl, hpos] at hwrite
  change decide ((advance s n).position < (step (advance s n)).value) = true ↔
    s.position < passPath s n + passStride s (passPath s n)
  rw [decide_eq_true_eq, hwrite, hpos]
  unfold passStride
  omega

theorem passPath_eventually_crosses (s : State) : ∃ n, s.position < passPath s n :=
  ⟨s.position + 1, (Nat.lt_succ_self _).trans_le ((passPath_strictMono s).id_le _)⟩

def passLength (s : State) : ℕ := Nat.find (passPath_eventually_crosses s)

theorem passLength_positive (s : State) : 0 < passLength s := by
  have he : s.position < passPath s (passLength s) := Nat.find_spec (passPath_eventually_crosses s)
  by_contra! hzero
  have hz : passLength s = 0 := Nat.eq_zero_of_le_zero hzero
  rw [hz] at he
  exact (Nat.not_lt_zero _) he

theorem passPath_before_length {s : State} {n : ℕ} (hn : n < passLength s) :
    passPath s n ≤ s.position :=
  Nat.le_of_not_lt (Nat.find_min (passPath_eventually_crosses s) hn)

theorem passLength_characterizes_crossing {s : State} (h : s.Valid) :
    (∀ n, n + 1 < passLength s → (step (advance s n)).crossed = false) ∧
      (step (advance s (passLength s - 1))).crossed = true := by
  constructor
  · intro n hn
    apply Bool.eq_false_iff.mpr
    intro hc
    exact Nat.not_lt_of_ge (passPath_before_length hn)
      ((pass_crossing_iff h n (passPath_before_length (by omega))).mp hc)
  · have hp := passLength_positive s
    rw [pass_crossing_iff h _ (passPath_before_length (by omega)),
      show passLength s - 1 + 1 = passLength s by omega]
    exact Nat.find_spec (passPath_eventually_crosses s)

theorem pass_cells {s : State} (h : s.Valid) {n i : ℕ} (hn : n ≤ passLength s)
    (hi : i < s.cells.size) :
    (advance s n).cells[i]! = s.cells[i]! +
      (if ∃ j < n, i = s.position - passPath s j then 1 else 0) := by
  classical
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    have hn' : n < passLength s := by omega
    have hpath := passPath_before_length hn'
    have hp := (pass_prefix h n hpath).1
    have hsize := advance_size s n
    have hv := advance_valid h n
    rw [advance, step_cells hv (by omega), if_neg (show i ≠ (advance s n).cells.size by omega)]
    by_cases hit : i = (advance s n).position
    · have hnew : ∃ j < n + 1, i = s.position - passPath s j :=
        ⟨n, Nat.lt_succ_self _, hit.trans hp⟩
      rw [if_pos hit, ih hn'.le, if_pos hnew]
      have hno : ¬ ∃ j < n, i = s.position - passPath s j := by
        rintro ⟨j, hj, he⟩
        have hm := passPath_strictMono s hj
        omega
      simp [hno]
    · rw [if_neg hit, ih hn'.le]
      have he : (∃ j < n + 1, i = s.position - passPath s j) ↔
          ∃ j < n, i = s.position - passPath s j := by
        constructor
        · rintro ⟨j, hj, hidx⟩
          have hne : j ≠ n := by
            intro hEq
            subst j
            exact hit (hidx.trans hp.symm)
          exact ⟨j, by omega, hidx⟩
        · rintro ⟨j, hj, hidx⟩
          exact ⟨j, by omega, hidx⟩
      by_cases hprev : ∃ j < n, i = s.position - passPath s j
      · rw [if_pos hprev, if_pos (he.mpr hprev)]
      · rw [if_neg hprev, if_neg (fun hx => hprev (he.mp hx))]

/-- The position at the next pass is the enlarged ring size minus the
amount by which the final jump exceeded the original starting position. -/
theorem position_at_next_pass {s : State} (h : s.Valid) :
    (advance s (passLength s)).position =
      s.cells.size + passLength s - (passPath s (passLength s) - s.position) := by
  let n := passLength s - 1
  have hs : n + 1 = passLength s := by
    have hp := passLength_positive s
    dsimp [n]
    omega
  have hpath : passPath s n ≤ s.position := passPath_before_length (by omega)
  have hv := advance_valid h n
  obtain ⟨hp, hcells⟩ := pass_prefix h n hpath
  have hwrite : (step (advance s n)).value = passStride s (passPath s n) := by
    rw [step_value hv, hcells _ le_rfl, hp]
    rfl
  have hc := (passLength_characterizes_crossing h).2
  change decide ((advance s n).position < (step (advance s n)).value) = true at hc
  rw [decide_eq_true_eq] at hc
  rw [← hs, advance, next_position_after_crossing hv hc, advance_size s n, hp, hwrite]
  change s.cells.size + n + 1 - (passStride s (passPath s n) - (s.position - passPath s n)) =
    s.cells.size + (n + 1) - (passPath s n + passStride s (passPath s n) - s.position)
  omega

theorem pass_new_cells {s : State} (h : s.Valid) {n i : ℕ} (hn : n ≤ passLength s)
    (hi : s.cells.size ≤ i) (hi' : i < (advance s n).cells.size) :
    (advance s n).cells[i]! = 0 := by
  induction n with
  | zero =>
    change i < s.cells.size at hi'
    omega
  | succ n ih =>
    have hn' : n < passLength s := by omega
    have hp := (pass_prefix h n (passPath_before_length hn')).1
    have hsize := advance_size s n
    have hpos := h.1
    change i < (step (advance s n)).next.cells.size at hi'
    rw [next_size] at hi'
    rw [advance, step_cells (advance_valid h n) (by omega), if_neg (by omega)]
    by_cases he : i = (advance s n).cells.size
    · rw [if_pos he]
    · rw [if_neg he, ih hn'.le (by omega)]

/-- A fresh block is traversed one cell at a time. -/
theorem passPath_fresh {s : State} {frontier : ℕ} (hfrontier : frontier ≤ s.position)
    (hfresh : ∀ i, frontier < i → i ≤ s.position → s.cells[i]! = 0)
    {n : ℕ} (hn : n ≤ s.position - frontier) : passPath s n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change passPath s n + passStride s (passPath s n) = n + 1
    rw [ih (by omega), passStride, hfresh _ (by omega) (by omega), Nat.zero_add]

/-- The writes in a pass consist of its initial fresh block of ones
followed by increments of already visited cells. -/
theorem pass_writes_by_frontier {s : State} (h : s.Valid) {frontier : ℕ}
    (hfrontier : frontier ≤ s.position)
    (hfresh : ∀ i, frontier < i → i ≤ s.position → s.cells[i]! = 0)
    (hold : ∀ i ≤ frontier, 0 < s.cells[i]!) :
    s.position - frontier < passLength s ∧
      ∀ n < passLength s, ((step (advance s n)).value = 1 ↔ n < s.position - frontier) := by
  have he := passPath_fresh hfrontier hfresh (n := s.position - frontier) le_rfl
  have hlen : s.position - frontier < passLength s := by
    have hc : s.position < passPath s (passLength s) := Nat.find_spec (passPath_eventually_crosses s)
    by_contra! hbad
    have hm := (passPath_strictMono s).monotone hbad
    omega
  refine ⟨hlen, fun n hn => ?_⟩
  obtain ⟨hp, hcells⟩ := pass_prefix h n (passPath_before_length hn)
  rw [step_value (advance_valid h n), hcells _ le_rfl, hp]
  by_cases hbefore : n < s.position - frontier
  · have hpath := passPath_fresh hfrontier hfresh hbefore.le
    rw [hpath, hfresh _ (by omega) (by omega)]
    simp [hbefore]
  · have hm := (passPath_strictMono s).monotone (Nat.le_of_not_lt hbefore)
    have hpos := hold _ (by omega : s.position - passPath s n ≤ frontier)
    omega

/-- The first pass from a given frontier leaves a uniformly positive
visited interval, and all cells after it are still zero. -/
theorem pass_updates_frontier {s : State} (h : s.Valid) {frontier : ℕ}
    (hfrontier : frontier ≤ s.position)
    (hfresh : ∀ i, frontier < i → i < s.cells.size → s.cells[i]! = 0)
    (hold : ∀ i ≤ frontier, 0 < s.cells[i]!) :
    (∀ i ≤ s.position, 0 < (advance s (passLength s)).cells[i]!) ∧
      ∀ i, s.position < i → i < (advance s (passLength s)).cells.size →
        (advance s (passLength s)).cells[i]! = 0 := by
  have hpos := h.1
  have hfresh' : ∀ i, frontier < i → i ≤ s.position → s.cells[i]! = 0 :=
    fun i hi hj => hfresh i hi (hj.trans_lt hpos)
  have hlen := (pass_writes_by_frontier h hfrontier hfresh' hold).1
  constructor
  · intro i hi
    rw [pass_cells h le_rfl (hi.trans_lt hpos)]
    by_cases hprior : i ≤ frontier
    · exact (hold i hprior).trans_le (Nat.le_add_right _ _)
    · let j := s.position - i
      have hj : j ≤ s.position - frontier := by dsimp [j]; omega
      have hpath := passPath_fresh hfrontier hfresh' hj
      have hh : ∃ k < passLength s, i = s.position - passPath s k :=
        ⟨j, hj.trans_lt hlen, by rw [hpath]; dsimp [j]; omega⟩
      rw [if_pos hh]
      omega
  · intro i hi hi'
    by_cases hsize : i < s.cells.size
    · rw [pass_cells h le_rfl hsize, hfresh i (by omega) hsize]
      have hh : ¬ ∃ k < passLength s, i = s.position - passPath s k := by
        rintro ⟨k, _, hk⟩
        omega
      rw [if_neg hh, Nat.zero_add]
    · exact pass_new_cells h le_rfl (Nat.le_of_not_lt hsize) hi'


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

def computedPassLength (s : State) : ℕ :=
  ((List.range' 1 (s.position + 1)).find?
    (fun n => decide (s.position < passPath s n))).getD 1

theorem computedPassLength_eq (s : State) : computedPassLength s = passLength s := by
  have hpos := passLength_positive s
  have hcap : passLength s ≤ s.position + 1 :=
    Nat.find_min' (passPath_eventually_crosses s)
      ((Nat.lt_succ_self _).trans_le ((passPath_strictMono s).id_le _))
  have hfind : (List.range' 1 (s.position + 1)).find?
      (fun n => decide (s.position < passPath s n)) = some (passLength s) := by
    rw [List.find?_range'_eq_some]
    refine ⟨decide_eq_true (Nat.find_spec (passPath_eventually_crosses s)), ?_, ?_⟩
    · rw [List.mem_range'_1]
      omega
    · intro j _ hj
      simp [Nat.not_lt_of_ge (passPath_before_length hj)]
  rw [computedPassLength, hfind]
  rfl

def phaseState : ℕ → State
  | 0 => (step initial).next
  | k + 1 => advance (phaseState k) (computedPassLength (phaseState k))

theorem phaseState_succ (k : ℕ) :
    phaseState (k + 1) = advance (phaseState k) (passLength (phaseState k)) := by
  rw [phaseState, computedPassLength_eq]

theorem phaseState_valid (k : ℕ) : (phaseState k).Valid := by
  induction k with
  | zero => exact trace_valid 1
  | succ k ih =>
    rw [phaseState_succ]
    exact advance_valid ih _

theorem advance_trace (n m : ℕ) :
    advance (trace n).1 m = (trace (n + m)).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [advance, ih, Nat.add_succ]
    rfl

/-- Number of literal writes already made when the given pass begins. -/
def phaseTime : ℕ → ℕ
  | 0 => 1
  | k + 1 => phaseTime k + computedPassLength (phaseState k)

theorem phaseTime_succ (k : ℕ) :
    phaseTime (k + 1) = phaseTime k + passLength (phaseState k) := by
  rw [phaseTime, computedPassLength_eq]

theorem phaseState_is_trace (k : ℕ) : phaseState k = (trace (phaseTime k)).1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [phaseTime_succ, phaseState_succ, ih, advance_trace]

def startPosition (k : ℕ) : ℕ := (phaseState k).position

def priorPosition : ℕ → ℕ
  | 0 => 0
  | k + 1 => startPosition k

def freshLength (k : ℕ) : ℕ := startPosition k - priorPosition k

def olderLength (k : ℕ) : ℕ := passLength (phaseState k) - freshLength k

def State.deficit (s : State) : ℕ := s.cells.size - (s.position + 1)

def phaseDeficit (k : ℕ) : ℕ := (phaseState k).deficit

def State.HasFrontier (s : State) (u : ℕ) : Prop :=
  (∀ i ≤ u, 0 < s.cells[i]!) ∧ (∀ i, u < i → i < s.cells.size → s.cells[i]! = 0)

theorem pass_cell_bound {s : State} (h : s.Valid) {cap : ℕ}
    (hcap : ∀ i < s.cells.size, s.cells[i]! ≤ cap) :
    ∀ i < (advance s (passLength s)).cells.size,
      (advance s (passLength s)).cells[i]! ≤ cap + 1 := by
  intro i hi
  by_cases hprior : i < s.cells.size
  · rw [pass_cells h le_rfl hprior]
    have hb := hcap i hprior
    split <;> omega
  · rw [pass_new_cells h le_rfl (by omega) hi]
    omega

theorem phase_cells_bound (k : ℕ) :
    ∀ i < (phaseState k).cells.size, (phaseState k).cells[i]! ≤ k + 1 := by
  induction k with
  | zero =>
    intro i hi
    change i < 2 at hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> decide
  | succ k ih =>
    rw [phaseState_succ]
    exact pass_cell_bound (phaseState_valid k) ih

private theorem pass_overshoot_bound {s : State} (h : s.Valid) {cap : ℕ}
    (hcap : ∀ i < s.cells.size, s.cells[i]! ≤ cap) :
    passPath s (passLength s) - s.position ≤ cap + 1 := by
  let n := passLength s - 1
  have hs : n + 1 = passLength s := by
    have hp := passLength_positive s
    dsimp [n]
    omega
  have hp : passPath s n ≤ s.position := passPath_before_length (by omega)
  have hb := hcap (s.position - passPath s n) ((Nat.sub_le _ _).trans_lt h.1)
  rw [← hs]
  change passPath s n + (s.cells[s.position - passPath s n]! + 1) -
    s.position ≤ cap + 1
  omega

theorem next_deficit {s : State} (h : s.Valid) :
    (advance s (passLength s)).deficit = passPath s (passLength s) - s.position - 1 := by
  have hs : 0 < s.cells.size := by have hp := h.1; omega
  have hcap := pass_overshoot_bound h (cap := s.cells.size - 1) (by
    intro i hi
    have hcell := h.2 i hi
    omega)
  have hc : s.position < passPath s (passLength s) := Nat.find_spec (passPath_eventually_crosses s)
  rw [State.deficit, position_at_next_pass h, advance_size]
  omega

theorem pass_deficit_bound {s : State} (h : s.Valid) {cap : ℕ}
    (hcap : ∀ i < s.cells.size, s.cells[i]! ≤ cap) :
    (advance s (passLength s)).deficit ≤ cap := by
  rw [next_deficit h]
  have ho := pass_overshoot_bound h hcap
  omega

theorem phase_deficit_bound (k : ℕ) : phaseDeficit k ≤ k := by
  cases k with
  | zero => decide
  | succ k =>
    rw [phaseDeficit, phaseState_succ]
    exact pass_deficit_bound (phaseState_valid k) (phase_cells_bound k)

theorem start_position_balance (k : ℕ) :
    startPosition (k + 1) + phaseDeficit (k + 1) =
      startPosition k + phaseDeficit k + passLength (phaseState k) := by
  have size : (phaseState (k + 1)).cells.size = (phaseState k).cells.size +
      passLength (phaseState k) := by
    rw [phaseState_succ, advance_size]
  have hk := (phaseState_valid k).1
  have hn := (phaseState_valid (k + 1)).1
  unfold startPosition phaseDeficit State.deficit
  omega

theorem fresh_block_ones {s : State} (h : s.Valid) {u : ℕ}
    (hfrontier : u ≤ s.position) (hfresh : s.HasFrontier u) :
    ∀ i, u < i → i ≤ s.position → (advance s (passLength s)).cells[i]! = 1 := by
  intro i hlow hhigh
  have hv : i < s.cells.size := hhigh.trans_lt h.1
  have hz : ∀ i, u < i → i ≤ s.position → s.cells[i]! = 0 :=
    fun j hj hj' => hfresh.2 j hj (hj'.trans_lt h.1)
  have hlen := (pass_writes_by_frontier h hfrontier hz hfresh.1).1
  let n := s.position - i
  have hn : n ≤ s.position - u := by dsimp [n]; omega
  have hpath := passPath_fresh hfrontier hz hn
  have hit : ∃ j < passLength s, i = s.position - passPath s j :=
    ⟨n, hn.trans_lt hlen, by rw [hpath]; dsimp [n]; omega⟩
  rw [pass_cells h le_rfl hv, if_pos hit, hfresh.2 i hlow hv]

/-- Leaving the previous fresh block takes at least half its length in moves. -/
theorem previous_block_length_bound {s : State} (h : s.Valid) {u v : ℕ}
    (hu : u ≤ s.position) (hv : v ≤ u)
    (hfresh : s.HasFrontier u) (hones : ∀ i, v < i → i ≤ u → s.cells[i]! = 1) :
    (u - v + 1) / 2 ≤ passLength s - (s.position - u) := by
  let L := s.position - u
  let M := (u - v + 1) / 2
  have hz : ∀ i, u < i → i ≤ s.position → s.cells[i]! = 0 :=
    fun i hi hj => hfresh.2 i hi (hj.trans_lt h.1)
  have hL : passPath s L = L := passPath_fresh hu hz le_rfl
  have hlen : L < passLength s := (pass_writes_by_frontier h hu hz hfresh.1).1
  have path : ∀ j ≤ M, passPath s (L + j) = L + 2*j := by
    intro j
    induction j with
    | zero => simpa using hL
    | succ j ih =>
      intro hj
      have hprev := ih (by omega : j ≤ M)
      have hinside : 2*j < u - v := by dsimp [M] at hj; omega
      rw [Nat.add_succ]
      change passPath s (L + j) + passStride s (passPath s (L + j)) = _
      rw [hprev, passStride, hones _ (by dsimp [L] at *; omega) (by dsimp [L] at *; omega)]
      omega
  by_contra! he
  have hM : passLength s - L ≤ M := by change passLength s - L < M at he; omega
  have hdiff : L + (passLength s - L) = passLength s := by omega
  have hpath := path _ hM
  rw [hdiff] at hpath
  have hc := Nat.find_spec (passPath_eventually_crosses s)
  change s.position < passPath s (passLength s) at hc
  dsimp [L, M] at *
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem phase_seed :
    (∀ k : Fin 9, startPosition k < startPosition (k+1)) ∧
      freshLength 8 = 49 ∧ freshLength 9 = 82 ∧ phaseTime 10 = 344 := by
  decide +kernel

def PhaseInvariant (k : ℕ) : Prop :=
  priorPosition k < startPosition k ∧ (phaseState k).HasFrontier (priorPosition k)

private theorem phase_at_zero : PhaseInvariant 0 := by
  change 0 < 1 ∧ ((∀ i ≤ 0, 0 < (phaseState 0).cells[i]!) ∧
    (∀ i, 0 < i → i < (phaseState 0).cells.size → (phaseState 0).cells[i]! = 0))
  refine ⟨by decide, ?_, ?_⟩
  · intro i hi
    have he : i = 0 := by omega
    subst i
    decide
  · intro i hi hsize
    change i < 2 at hsize
    have he : i = 1 := by omega
    subst i
    decide

private theorem phase_invariant_next {k : ℕ} (h : PhaseInvariant k)
    (hadvance : startPosition k < startPosition (k + 1)) : PhaseInvariant (k + 1) := by
  refine ⟨hadvance, ?_⟩
  rw [phaseState_succ, priorPosition]
  exact pass_updates_frontier (phaseState_valid k) h.1.le h.2.2 h.2.1

private theorem phase_initial (k : ℕ) (hk : k ≤ 9) : PhaseInvariant k := by
  induction k with
  | zero => exact phase_at_zero
  | succ k ih =>
    exact phase_invariant_next (ih (by omega)) (phase_seed.1 ⟨k, by omega⟩)

theorem total_length {k : ℕ} (h : PhaseInvariant k) :
    passLength (phaseState k) = freshLength k + olderLength k := by
  have hf : ∀ i, priorPosition k < i → i ≤ startPosition k → (phaseState k).cells[i]! = 0 :=
    fun i hi hj => h.2.2 i hi (hj.trans_lt (phaseState_valid k).1)
  have hlen := (pass_writes_by_frontier (phaseState_valid k) h.1.le hf h.2.1).1
  change freshLength k < passLength (phaseState k) at hlen
  unfold olderLength
  omega

private theorem previous_block_bound {k : ℕ} (ha : PhaseInvariant k)
    (hb : PhaseInvariant (k + 1)) : (freshLength k + 1) / 2 ≤ olderLength (k + 1) := by
  have hones : ∀ i, priorPosition k < i → i ≤ startPosition k → (phaseState (k + 1)).cells[i]! = 1 := by
    rw [phaseState_succ]
    exact fresh_block_ones (phaseState_valid k) ha.1.le ha.2
  exact previous_block_length_bound (phaseState_valid (k + 1)) hb.1.le ha.1.le hb.2 hones

private theorem frontier_growth_step {k : ℕ} (ha : PhaseInvariant k)
    (hb : PhaseInvariant (k + 1)) (hlarge : 4 * (k + 2) ≤ freshLength k) :
    PhaseInvariant (k + 2) ∧ 4 * freshLength (k + 1) + freshLength k ≤ 4 * freshLength (k + 2) := by
  have hl := previous_block_bound ha hb
  have hbdef := phase_deficit_bound (k + 2)
  have hbalance := start_position_balance (k + 1)
  rw [total_length hb] at hbalance
  change startPosition (k + 2) + phaseDeficit (k + 2) =
    startPosition (k + 1) + phaseDeficit (k + 1) +
      (freshLength (k + 1) + olderLength (k + 1)) at hbalance
  have hL : 0 < freshLength (k + 1) := by
    have hh := hb.1
    change 0 < startPosition (k + 1) - priorPosition (k + 1)
    omega
  have hstep : startPosition (k + 1) < startPosition (k + 2) := by omega
  refine ⟨phase_invariant_next hb hstep, ?_⟩
  change _ ≤ 4 * (startPosition (k + 2) - startPosition (k + 1))
  omega

theorem frontier_seed_induction (n : ℕ) :
    PhaseInvariant (8 + n) ∧ PhaseInvariant (9 + n) ∧
      4 * (10 + n) ≤ freshLength (8 + n) ∧ 4 * (11 + n) ≤ freshLength (9 + n) := by
  induction n with
  | zero =>
    exact ⟨phase_initial 8 (by decide), phase_initial 9 (by decide),
      by rw [show 8 + 0 = 8 by decide, phase_seed.2.1]; decide,
      by rw [show 9 + 0 = 9 by decide, phase_seed.2.2.1]; decide⟩
  | succ n ih =>
    obtain ⟨hp, hq, hl, hm⟩ := ih
    have hq' : PhaseInvariant (8+n+1) := by rwa [show 8+n+1 = 9+n by omega]
    have h := frontier_growth_step hp hq' (by rw [show 8+n+2 = 10+n by omega]; exact hl)
    rw [show 8 + (n+1) = 9+n by omega, show 9 + (n+1) = 8+n+2 by omega]
    exact ⟨hq, h.1, by omega, by
      have hg := h.2
      rw [show 8+n+1 = 9+n by omega] at hg
      omega⟩

theorem all_frontiers (k : ℕ) : PhaseInvariant k := by
  by_cases hk : k ≤ 9
  · exact phase_initial k hk
  · have h := (frontier_seed_induction (k - 8)).1
    rwa [show 8 + (k - 8) = k by omega] at h

theorem consecutive_growth {k : ℕ} (hk : 9 ≤ k) :
    4 * freshLength k + freshLength (k - 1) ≤ 4 * freshLength (k + 1) := by
  let n := k - 9
  have he : 9 + n = k := by dsimp [n]; omega
  obtain ⟨hp, hq, hL, _⟩ := frontier_seed_induction n
  have hq' : PhaseInvariant (8+n+1) := by rwa [show 8+n+1 = 9+n by omega]
  have h := (frontier_growth_step hp hq' (by rw [show 8+n+2 = 10+n by omega]; exact hL)).2
  simpa only [show 8+n = k-1 by omega, show k-1+1 = k by omega,
    show k-1+2 = k+1 by omega] using h

theorem two_pass_growth {k : ℕ} (hk : 9 ≤ k) :
    5 * freshLength k ≤ 4 * freshLength (k + 2) := by
  have h₁ := consecutive_growth hk
  have h₂ := consecutive_growth (k := k+1) (by omega)
  rw [Nat.add_sub_cancel] at h₂
  change 4 * freshLength (k + 1) + freshLength k ≤ 4 * freshLength (k + 2) at h₂
  omega


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset

def clock (k : ℕ) : ℕ := freshLength k + phaseDeficit k

def olderDistance (k : ℕ) : ℕ :=
  ∑ n ∈ range (olderLength k), writtenAt (phaseTime k + freshLength k + n)

theorem literal_phase_write (k n : ℕ) :
    writtenAt (phaseTime k + n) = (step (advance (phaseState k) n)).value := by
  rw [writtenAt, phaseState_is_trace, advance_trace]

theorem phaseTime_strictMono : StrictMono phaseTime :=
  strictMono_nat_of_lt_succ fun k => by
    rw [phaseTime_succ]
    exact Nat.lt_add_of_pos_right (passLength_positive _)

theorem phase_write_one_iff {k n : ℕ} (hn : n < passLength (phaseState k)) :
    writtenAt (phaseTime k + n) = 1 ↔ n < freshLength k := by
  have h := all_frontiers k
  have hf : ∀ i, priorPosition k < i → i ≤ startPosition k → (phaseState k).cells[i]! = 0 :=
    fun i hi hj => h.2.2 i hi (hj.trans_lt (phaseState_valid k).1)
  rw [literal_phase_write]
  exact (pass_writes_by_frontier (phaseState_valid k) h.1.le hf h.2.1).2 n hn

theorem olderLength_positive (k : ℕ) : 0 < olderLength k := by
  have h := all_frontiers k
  have hf : ∀ i, priorPosition k < i → i ≤ startPosition k → (phaseState k).cells[i]! = 0 :=
    fun i hi hj => h.2.2 i hi (hj.trans_lt (phaseState_valid k).1)
  exact Nat.sub_pos_of_lt (pass_writes_by_frontier (phaseState_valid k) h.1.le hf h.2.1).1

theorem clock_step (k : ℕ) : clock (k + 1) = clock k + olderLength k := by
  have b := start_position_balance k
  have hs := (all_frontiers (k + 1)).1
  rw [total_length (all_frontiers k)] at b
  unfold clock
  rw [freshLength, priorPosition]
  change startPosition k < startPosition (k + 1) at hs
  omega

theorem priorPosition_sum (k : ℕ) : priorPosition k = ∑ j ∈ range k, freshLength j := by
  induction k with
  | zero => simp [priorPosition]
  | succ k ih =>
    rw [priorPosition, sum_range_succ, ← ih, freshLength]
    have h := (all_frontiers k).1
    omega

private theorem passPath_eq_sum (k : ℕ) {n : ℕ} (hn : n ≤ passLength (phaseState k)) :
    passPath (phaseState k) n = ∑ j ∈ range n, writtenAt (phaseTime k + j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hold : n < passLength (phaseState k) := by omega
    obtain ⟨hp, he⟩ := pass_prefix (phaseState_valid k) n (passPath_before_length hold)
    have hval := step_value (advance_valid (phaseState_valid k) n)
    rw [he _ le_rfl, hp] at hval
    rw [sum_range_succ, literal_phase_write, hval, ← ih (by omega)]
    rfl

theorem olderDistance_eq (k : ℕ) :
    olderDistance k = (∑ j ∈ range k, freshLength j) + phaseDeficit (k + 1) + 1 := by
  have h := all_frontiers k
  have hf : ∀ i, priorPosition k < i → i ≤ startPosition k → (phaseState k).cells[i]! = 0 :=
    fun i hi hj => h.2.2 i hi (hj.trans_lt (phaseState_valid k).1)
  have hfresh := passPath_fresh h.1.le hf (n := freshLength k) le_rfl
  have htotal := total_length h
  have hsum := passPath_eq_sum k (n := passLength (phaseState k)) le_rfl
  have hs := passPath_eq_sum k (n := freshLength k) (by omega)
  rw [hfresh] at hs
  rw [htotal, sum_range_add, ← hs] at hsum
  have hpath : passPath (phaseState k) (passLength (phaseState k)) = freshLength k + olderDistance k := by
    rw [htotal]
    simpa only [olderDistance, Nat.add_assoc] using hsum
  have hcross : startPosition k < passPath (phaseState k) (passLength (phaseState k)) :=
    Nat.find_spec (passPath_eventually_crosses (phaseState k))
  have hd : phaseDeficit (k + 1) =
      passPath (phaseState k) (passLength (phaseState k)) - startPosition k - 1 := by
    rw [phaseDeficit, phaseState_succ, next_deficit (phaseState_valid k)]
    rfl
  rw [hpath] at hd hcross
  rw [← priorPosition_sum]
  unfold freshLength at hd hcross
  have hprior := h.1
  omega

theorem freshLength_lower_bound (n : ℕ) :
    (82 : ℝ) * (5/4 : ℝ)^n ≤ (freshLength (9 + 2*n) : ℝ) := by
  induction n with
  | zero => norm_num [phase_seed.2.2.1]
  | succ n ih =>
    have hstep := two_pass_growth (k := 9 + 2*n) (by omega)
    have hreal : (5 : ℝ) * freshLength (9 + 2*n) ≤
        4 * freshLength (9 + 2*(n+1)) := by
      rw [show 9 + 2*(n+1) = (9 + 2*n) + 2 by omega]
      exact_mod_cast hstep
    have hmul := mul_le_mul_of_nonneg_right ih (show (0 : ℝ) ≤ 5/4 by norm_num)
    rw [pow_succ]
    linarith


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset

private theorem trajectory_after {stride : ℕ → ℕ} (first j n : ℕ) :
    trajectory stride first (j + n) =
      trajectory stride (trajectory stride first j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change trajectory stride first (j+n) + stride (trajectory stride first (j+n)) =
      trajectory stride (trajectory stride first j) n + stride (trajectory stride (trajectory stride first j) n)
    rw [ih]

private theorem translated_trajectory (stride : ℕ → ℕ) (offset first n : ℕ) :
    trajectory stride (offset + first) n =
      offset + trajectory (fun d => stride (offset + d)) first n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trajectory, ih, Nat.add_assoc]

def VisitedInPass (s : State) (i : ℕ) : Prop :=
  ∃ j < passLength s, i = s.position - passPath s j

private theorem visits_on_translated_path (s : State) (offset j first : ℕ)
    (hj : passPath s j = offset + first) {d : ℕ} (hd : first ≤ d) (hp : offset + d ≤ s.position) :
    VisitedInPass s (s.position - (offset + d)) ↔
      ∃ n, trajectory (fun x => passStride s (offset+x)) first n = d := by
  have after (n : ℕ) : passPath s (j+n) =
      offset + trajectory (fun x => passStride s (offset+x)) first n := by
    unfold passPath at *
    rw [trajectory_after, hj, translated_trajectory]
  constructor
  · rintro ⟨n, hn, he⟩
    have hbefore := passPath_before_length hn
    have hpos : passPath s n = offset + d := by omega
    have hnj : j ≤ n := by
      by_contra! hlt
      have hmono := passPath_strictMono s hlt
      omega
    have ha := after (n - j)
    rw [show j + (n-j) = n by omega, hpos] at ha
    exact ⟨n-j, by omega⟩
  · rintro ⟨n, he⟩
    have ha := after n
    rw [he] at ha
    refine ⟨j+n, ?_, by rw [ha]⟩
    by_contra! hn
    have hmono := (passPath_strictMono s).monotone hn
    have hc : s.position < passPath s (passLength s) :=
      Nat.find_spec (passPath_eventually_crosses s)
    omega

def BlockProfile (s : State) (lo top margin m filled : ℕ) : Prop :=
  ∃ high ⊆ range m, high.card = filled ∧
    ∀ d, margin ≤ d → d < top - lo →
      s.cells[top-d]! = if d % m ∈ high then m else m-1

/-- Deep enough inside a block, the visits of the literal pass are
exactly one unfilled congruence class. A cap on cells to the right of
the block's lower end bounds the first landing's offset. -/
theorem block_visit_class {s : State} {lo top margin m cap : ℕ} (h : s.Valid)
    (htop : top ≤ s.position) (hm : 2 ≤ m) (high : Finset ℕ)
    (hmissing : ∃ r < m, r ∉ high)
    (hcap : ∀ i, lo < i → i < s.cells.size → s.cells[i]! ≤ cap)
    (hprofile : ∀ d, margin ≤ d → d < top - lo →
      s.cells[top-d]! = if d % m ∈ high then m else m-1) :
    ∃ r < m, r ∉ high ∧ ∀ d, margin + cap + 1 + m*m ≤ d → d < top - lo →
      (VisitedInPass s (top-d) ↔ d % m = r) := by
  by_cases hempty : top - lo ≤ margin + cap + 1 + m*m
  · obtain ⟨r, hr, hr'⟩ := hmissing
    exact ⟨r, hr, hr', fun d hd hd' => by omega⟩
  let offset := s.position - top
  let edge := offset + margin
  have hfind : ∃ j, edge ≤ passPath s j := ⟨edge, (passPath_strictMono s).id_le edge⟩
  let j := Nat.find hfind
  have hj : edge ≤ passPath s j := Nat.find_spec hfind
  have hjcap : passPath s j ≤ edge + cap + 1 := by
    by_cases hjzero : j = 0
    · rw [hjzero]
      change 0 ≤ _
      omega
    · let prev := j-1
      have hjprev : prev + 1 = j := by dsimp [prev]; omega
      have hprev : passPath s prev < edge :=
        Nat.lt_of_not_ge (Nat.find_min hfind (show prev < j by dsimp [prev]; omega))
      have hidx : lo < s.position - passPath s prev := by dsimp [edge, offset] at hprev; omega
      have hb := hcap _ hidx ((Nat.sub_le _ _).trans_lt h.1)
      rw [← hjprev]
      change passPath s prev + (s.cells[s.position - passPath s prev]! + 1) ≤ _
      omega
  let first := passPath s j - offset
  have hjfirst : passPath s j = offset + first := by dsimp [first, edge] at *; omega
  have hfirst_min : margin ≤ first := by dsimp [edge, first] at *; omega
  have hfirst_max : first ≤ margin + cap + 1 := by dsimp [edge, first] at *; omega
  have hfirst_inside : first < top-lo := by omega
  have hstride (d : ℕ) (hd : first ≤ d) (hq : d ≤ top-lo-1) :
      passStride s (offset + d) = residueStride m high d := by
    unfold passStride residueStride
    rw [show s.position - (offset+d) = top-d by dsimp [offset]; omega,
      hprofile d (hfirst_min.trans hd) (by omega)]
    split <;> omega
  obtain ⟨r, hr, hr', hvis⟩ := visits_one_class_on_interval (m := m) (first := first)
    (limit := top-lo-1) (by omega) high (fun d => passStride s (offset+d))
      (fun d => Nat.zero_lt_succ _) hmissing hstride
  refine ⟨r, hr, hr', fun d hd hinside => ?_⟩
  rw [← hvis d (by omega) (by omega)]
  have hs : s.position - (offset+d) = top-d := by dsimp [offset]; omega
  rw [← hs]
  exact visits_on_translated_path s offset j first hjfirst (by omega) (by dsimp [offset]; omega)

theorem phase_younger_cell_bound (j t : ℕ) :
    ∀ i, priorPosition j < i → i < (phaseState (j+1+t)).cells.size →
      (phaseState (j+1+t)).cells[i]! ≤ t+1 := by
  induction t with
  | zero =>
    intro i hi hsize
    by_cases htop : i ≤ startPosition j
    · have ho : (phaseState (j+1)).cells[i]! = 1 := by
        rw [phaseState_succ]
        exact fresh_block_ones (phaseState_valid j) (all_frontiers j).1.le (all_frontiers j).2 i hi htop
      simp [ho]
    · have hz := (all_frontiers (j+1)).2.2 i
        (show priorPosition (j+1) < i from Nat.lt_of_not_ge htop) hsize
      simp [hz]
  | succ t ih =>
    change ∀ i, priorPosition j < i → i < (phaseState (j+1+t+1)).cells.size →
      (phaseState (j+1+t+1)).cells[i]! ≤ t+1+1
    intro i hi hsize
    rw [phaseState_succ] at hsize ⊢
    by_cases hprior : i < (phaseState (j+1+t)).cells.size
    · rw [pass_cells (phaseState_valid (j+1+t)) le_rfl hprior]
      have hb := ih i hi hprior
      split <;> omega
    · rw [pass_new_cells (phaseState_valid (j+1+t)) le_rfl (by omega) hsize]
      omega

/-- The stage at the beginning of the `t+1`st pass over an old block.
The first coordinate is the modulus and the second is the number of
classes already filled at that modulus. -/
def blockStage : ℕ → ℕ × ℕ
  | 0 => (2, 0)
  | t+1 =>
      let (m, filled) := blockStage t
      if filled + 1 < m then (m, filled+1) else (m+1, 0)

theorem stage_spec (t : ℕ) :
    2 ≤ (blockStage t).1 ∧ (blockStage t).2 < (blockStage t).1 ∧
      (blockStage t).1.choose 2 + (blockStage t).2 = t+1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    generalize he : blockStage t = stage at ih
    obtain ⟨m, r⟩ := stage
    rw [blockStage, he]
    dsimp only at *
    split
    · dsimp only
      omega
    · dsimp only
      have hchoose : (m+1).choose 2 = m + m.choose 2 := by
        calc
          _ = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
          _ = _ := by rw [Nat.choose_one_right]
      rw [hchoose]
      omega

def entryMargin : ℕ → ℕ
  | 0 => 0
  | t+1 => entryMargin t + (t+1) + 1 + (blockStage t).1 * (blockStage t).1

private theorem advance_block_profile {s : State} {lo top R m filled cap : ℕ}
    (h : s.Valid) (htop : top ≤ s.position) (hm : 2 ≤ m) (hfilled : filled < m)
    (hcap : ∀ i, lo < i → i < s.cells.size → s.cells[i]! ≤ cap)
    (hprofile : BlockProfile s lo top R m filled) :
    let margin := R + cap + 1 + m*m
    let next := advance s (passLength s)
    ∃ target < m,
      (∀ d, margin ≤ d → d < top-lo → (VisitedInPass s (top-d) ↔ d % m = target)) ∧
      (if filled+1 < m then BlockProfile next lo top margin m (filled+1)
        else BlockProfile next lo top margin (m+1) 0) := by
  classical
  obtain ⟨high, hsub, hcard, hprofile⟩ := hprofile
  have hmissing : ∃ r < m, r ∉ high := by
    by_contra! he
    have hsub' : range m ⊆ high := fun i hi => he i (mem_range.mp hi)
    have hb := card_le_card hsub'
    rw [card_range, hcard] at hb
    omega
  obtain ⟨target, ht, htlow, hvis⟩ := block_visit_class h htop hm high hmissing hcap hprofile
  dsimp only
  refine ⟨target, ht, hvis, ?_⟩
  let grown := insert target high
  have hgsub : grown ⊆ range m := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_range.mpr ht
    · exact hsub hi
  have hgcard : grown.card = filled+1 := by
    rw [show grown = insert target high by rfl, card_insert_of_notMem htlow, hcard]
  have values (d : ℕ) (hd : R+cap+1+m*m ≤ d) (hinside : d < top-lo) :
      (advance s (passLength s)).cells[top-d]! = (if d % m ∈ grown then m else m-1) := by
    rw [pass_cells h le_rfl ((Nat.sub_le top d).trans_lt (htop.trans_lt h.1)),
      hprofile d (by omega) hinside]
    have hvis := hvis d hd hinside
    unfold VisitedInPass at hvis
    by_cases he : d % m = target
    · have hnot : d % m ∉ high := he.symm ▸ htlow
      rw [if_neg hnot, if_pos (hvis.mpr he), if_pos (mem_insert.mpr (Or.inl he))]
      omega
    · rw [if_neg (fun hh => he (hvis.mp hh))]
      have hmem : d % m ∈ grown ↔ d % m ∈ high := by
        change d % m ∈ insert target high ↔ _
        simp [he]
      by_cases hhigh : d % m ∈ high
      · rw [if_pos hhigh, if_pos (hmem.mpr hhigh), Nat.add_zero]
      · rw [if_neg hhigh, if_neg (fun hh => hhigh (hmem.mp hh)), Nat.add_zero]
  split
  · exact ⟨grown, hgsub, hgcard, values⟩
  · rename_i hlast
    have hall : grown = range m := eq_of_subset_of_card_le hgsub (by rw [hgcard, card_range]; omega)
    refine ⟨∅, empty_subset _, card_empty, fun d hd hd' => ?_⟩
    rw [values d hd hd', hall, if_pos (mem_range.mpr (Nat.mod_lt _ (by omega)))]
    simp

theorem all_block_profiles (j t : ℕ) :
    BlockProfile (phaseState (j+1+t)) (priorPosition j) (startPosition j)
      (entryMargin t) (blockStage t).1 (blockStage t).2 := by
  induction t with
  | zero =>
    refine ⟨∅, empty_subset _, card_empty, fun d _ hd => ?_⟩
    have hf := fresh_block_ones (phaseState_valid j) (all_frontiers j).1.le (all_frontiers j).2
      (startPosition j - d) (by omega) (Nat.sub_le _ _)
    change (phaseState (j+1)).cells[startPosition j - d]! = (if d % 2 ∈ (∅ : Finset ℕ) then 2 else 1)
    rw [phaseState_succ]
    simpa using hf
  | succ t ih =>
    have hs := stage_spec t
    generalize he : blockStage t = stage at ih hs
    obtain ⟨m, filled⟩ := stage
    have htop : startPosition j ≤ (phaseState (j+1+t)).position := by
      have hmono : StrictMono startPosition := strictMono_nat_of_lt_succ fun k =>
        (all_frontiers (k+1)).1
      exact hmono.monotone (by omega)
    obtain ⟨_, _, _, hp⟩ := advance_block_profile (phaseState_valid (j+1+t)) htop
      hs.1 hs.2.1 (phase_younger_cell_bound j t) ih
    rw [show j+1+(t+1) = (j+1+t)+1 by omega, phaseState_succ, entryMargin, blockStage, he]
    by_cases hh : filled+1 < m
    · simpa [hh] using hp
    · simpa [hh] using hp

theorem phase_block_visits_class (j t : ℕ) :
    ∃ target < (blockStage t).1, ∀ d, entryMargin (t+1) ≤ d → d < freshLength j →
      (VisitedInPass (phaseState (j+1+t)) (startPosition j-d) ↔ d % (blockStage t).1 = target) := by
  have hs := stage_spec t
  have hmono : StrictMono startPosition := strictMono_nat_of_lt_succ fun k => (all_frontiers (k+1)).1
  have htop : startPosition j ≤ (phaseState (j+1+t)).position := hmono.monotone (by omega)
  obtain ⟨target, ht, hv, _⟩ := advance_block_profile (phaseState_valid (j+1+t)) htop
    hs.1 hs.2.1 (phase_younger_cell_bound j t) (all_block_profiles j t)
  exact ⟨target, ht, hv⟩

theorem stage_triangular_bounds (t : ℕ) :
    (blockStage t).1.choose 2 ≤ t+1 ∧ t+1 < ((blockStage t).1+1).choose 2 := by
  obtain ⟨_, hr, hs⟩ := stage_spec t
  let m := (blockStage t).1
  have hchoose : (m+1).choose 2 = m + m.choose 2 := by
    calc
      _ = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
      _ = _ := by rw [Nat.choose_one_right]
  change m.choose 2 ≤ t+1 ∧ t+1 < (m+1).choose 2
  change m.choose 2 + (blockStage t).2 = t+1 at hs
  change (blockStage t).2 < m at hr
  omega

private theorem twice_choose_add (m : ℕ) : 2*m.choose 2 + m = m*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hchoose : (m+1).choose 2 = m + m.choose 2 := by
      calc
        _ = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
        _ = _ := by rw [Nat.choose_one_right]
    change 2*(m+1).choose 2 + (m+1) = (m+1)*(m+1)
    rw [hchoose]
    nlinarith

theorem entryMargin_bound (t : ℕ) : entryMargin t ≤ 3*t*(t+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let m := (blockStage t).1
    have hm : 2 ≤ m := (stage_spec t).1
    have hc : m.choose 2 ≤ t+1 := (stage_triangular_bounds t).1
    have hsq := twice_choose_add m
    have hm2 := Nat.mul_le_mul_right m hm
    have hcap : m*m ≤ 4*(t+1) := by omega
    change entryMargin t + (t+1) + 1 + m*m ≤ 3*(t+1)*(t+1+1)
    nlinarith


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset

private theorem count_changed_prefix (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (N R : ℕ) (he : ∀ d, R ≤ d → d < N → (p d ↔ q d)) :
    |(((range N).filter p).card : ℝ) - ((range N).filter q).card| ≤ R := by
  have upper (a b : ℕ → Prop) [DecidablePred a] [DecidablePred b]
      (hab : ∀ d, R ≤ d → d < N → a d → b d) :
      ((range N).filter a).card ≤ ((range N).filter b).card + R := by
    have hs : (range N).filter a ⊆ (range N).filter b ∪ range R := by
      intro i hi
      obtain ⟨hn, ha⟩ := mem_filter.mp hi
      by_cases hr : i < R
      · exact mem_union_right _ (mem_range.mpr hr)
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, hab i (Nat.le_of_not_lt hr) (mem_range.mp hn) ha⟩)
    exact (card_le_card hs).trans (by simpa using card_union_le ((range N).filter b) (range R))
  have h₁ := upper p q fun d hd hu => (he d hd hu).mp
  have h₂ := upper q p fun d hd hu => (he d hd hu).mpr
  have h₁' : (((range N).filter p).card : ℝ) ≤ ((range N).filter q).card + R := by exact_mod_cast h₁
  have h₂' : (((range N).filter q).card : ℝ) ≤ ((range N).filter p).card + R := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

private theorem uniform_class_count {m : ℕ} (hm : 0 < m) (L r : ℕ) :
    |(((range L).filter (fun d => d % m = r % m)).card : ℝ) - (L : ℝ) / m| ≤ 1 := by
  let c := ((range L).filter (fun d => d % m = r % m)).card
  have hc : c = L/m + if r % m < L % m then 1 else 0 :=
    (Nat.count_eq_card_filter_range (fun d => d ≡ r [MOD m]) L).symm.trans
      (Nat.count_modEq_card L hm r)
  have hdiv := Nat.mod_add_div L m
  have hmod := Nat.mod_lt L hm
  have he : (L : ℝ) / m = (L / m : ℕ) + (L % m : ℕ) / (m : ℝ) := by
    have hcast : (L % m : ℕ) + (m : ℝ) * (L / m : ℕ) = (L : ℝ) := by exact_mod_cast hdiv
    symm
    apply (eq_div_iff (by positivity : (m : ℝ) ≠ 0)).mpr
    field_simp
    linarith
  have h₀ : 0 ≤ ((L % m : ℕ) : ℝ) / (m : ℝ) := by positivity
  have h₁ : ((L % m : ℕ) : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hmod.le)
  change |(c : ℝ) - _| ≤ _
  rw [hc, Nat.cast_add, he, abs_le]
  split <;> norm_num <;> constructor <;> linarith

/-- Writes within the block born at pass `j`, on its `t+1`st later pass. -/
noncomputable def blockVisitCount (j t : ℕ) : ℕ := by
  classical
  exact ((range (freshLength j)).filter
    (fun d => VisitedInPass (phaseState (j+1+t)) (startPosition j-d))).card

theorem block_count_error (j t : ℕ) :
    |(blockVisitCount j t : ℝ) - (freshLength j : ℝ) / (blockStage t).1| ≤
      (3*(t+1)*(t+2)+1 : ℝ) := by
  classical
  obtain ⟨r, hr, hclass⟩ := phase_block_visits_class j t
  let m := (blockStage t).1
  let c := ((range (freshLength j)).filter (fun d => d % m = r % m)).card
  have he := count_changed_prefix
    (fun d => VisitedInPass (phaseState (j+1+t)) (startPosition j-d)) (fun d => d % m = r % m)
    (freshLength j) (entryMargin (t+1)) (fun d hd hu => by
      simpa only [m, Nat.mod_eq_of_lt hr] using hclass d hd hu)
  have hc := uniform_class_count (m := m) (by have hm := (stage_spec t).1; omega) (freshLength j) r
  have hb : (entryMargin (t+1) : ℝ) ≤ 3*(t+1)*(t+2) := by
    exact_mod_cast entryMargin_bound (t+1)
  change |(blockVisitCount j t : ℝ) - (freshLength j : ℝ) / m| ≤ _
  calc
    _ ≤ |(blockVisitCount j t : ℝ) - c| + |(c : ℝ) - (freshLength j : ℝ) / m| := abs_sub_le _ _ _
    _ ≤ (entryMargin (t+1) : ℝ) + 1 := add_le_add he hc
    _ ≤ _ := by linarith


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset

noncomputable def visitedCells (s : State) (limit : ℕ) : Finset ℕ := by
  classical
  exact (range limit).filter (VisitedInPass s)

private theorem older_length_count (k : ℕ) :
    olderLength k = (visitedCells (phaseState k) (priorPosition k+1)).card := by
  classical
  unfold visitedCells
  let s := phaseState k
  let L := freshLength k
  let u := priorPosition k
  have h := all_frontiers k
  have hL : L = s.position-u := rfl
  have htotal : passLength s = L + olderLength k := total_length h
  have hf : ∀ i, u < i → i ≤ s.position → s.cells[i]! = 0 :=
    fun i hi hj => h.2.2 i hi (hj.trans_lt (phaseState_valid k).1)
  have hpathL : passPath s L = L := passPath_fresh h.1.le hf (by rw [hL])
  rw [← card_range (olderLength k)]
  refine card_bij (fun n _ => s.position - passPath s (L+n)) ?_ ?_ ?_
  · intro n hn
    have hn' := mem_range.mp hn
    have hbefore : L+n < passLength s := by omega
    have hp := (passPath_strictMono s).monotone (Nat.le_add_right L n)
    rw [hpathL] at hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨L+n, hbefore, rfl⟩⟩
  · intro a ha b hb hab
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have hpa : passPath s (L+a) ≤ s.position := passPath_before_length (by omega)
    have hpb : passPath s (L+b) ≤ s.position := passPath_before_length (by omega)
    have he : passPath s (L+a) = passPath s (L+b) := by omega
    have hh := (passPath_strictMono s).injective he
    omega
  · intro i hi
    obtain ⟨hi, n, hn, hp⟩ := mem_filter.mp hi
    have hi' : i < u+1 := mem_range.mp hi
    change n < passLength s at hn
    change i = s.position - passPath s n at hp
    have hn' : L ≤ n := by
      by_contra! hlt
      have hnL : n ≤ s.position-u := by rw [← hL]; omega
      have hpn : passPath s n = n := passPath_fresh h.1.le hf hnL
      omega
    exact ⟨n-L, mem_range.mpr (by omega), by rw [show L+(n-L) = n by omega, hp]⟩

private theorem reverse_block_count (j : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (((range (freshLength j)).filter (fun d => p (startPosition j-d))).card) =
      ((Ioc (priorPosition j) (startPosition j)).filter p).card := by
  have hj := (all_frontiers j).1
  unfold freshLength
  refine card_bij (fun d _ => startPosition j-d) ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, hp⟩ := mem_filter.mp hd
    have hm := mem_range.mp hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, Nat.sub_le _ _⟩, hp⟩
  · intro a ha b hb hab
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    omega
  · intro i hi
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
    refine ⟨startPosition j-i, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [show startPosition j-(startPosition j-i) = i by omega]

private theorem partition_at_frontiers (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    ((range (priorPosition k+1)).filter p).card =
      ((range 1).filter p).card + ∑ j ∈ range k, ((Ioc (priorPosition j) (startPosition j)).filter p).card := by
  induction k with
  | zero => simp [priorPosition]
  | succ k ih =>
    rw [sum_range_succ, ← Nat.add_assoc, ← ih, priorPosition]
    have he : (range (startPosition k+1)).filter p =
        (range (priorPosition k+1)).filter p ∪ (Ioc (priorPosition k) (startPosition k)).filter p := by
      have h := (all_frontiers k).1
      change priorPosition k < startPosition k at h
      ext i
      simp only [mem_filter, mem_union, mem_range, mem_Ioc]
      change (i < startPosition k + 1 ∧ p i) ↔
        (i < priorPosition k + 1 ∧ p i) ∨ ((priorPosition k < i ∧ i ≤ startPosition k) ∧ p i)
      constructor
      · rintro ⟨hi, hp⟩
        by_cases hcut : i ≤ priorPosition k
        · exact Or.inl ⟨by omega, hp⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
      · rintro (⟨hi, hp⟩ | ⟨⟨_, hi⟩, hp⟩) <;> exact ⟨by omega, hp⟩
    have hd : Disjoint ((range (priorPosition k+1)).filter p)
        ((Ioc (priorPosition k) (startPosition k)).filter p) := by
      rw [disjoint_left]
      intro i
      simp only [mem_filter, mem_range, mem_Ioc]
      omega
    rw [he, card_union_of_disjoint hd]

noncomputable def originCount (k : ℕ) : ℕ := by
  classical
  exact ((range 1).filter (fun i => VisitedInPass (phaseState k) i)).card

theorem older_length_partition (k : ℕ) :
    olderLength k = originCount k + ∑ j ∈ range k, blockVisitCount j (k-(j+1)) := by
  classical
  rw [older_length_count, visitedCells, partition_at_frontiers]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [blockVisitCount, show j+1+(k-(j+1)) = k by omega]
  exact (reverse_block_count j (VisitedInPass (phaseState k))).symm

noncomputable def phaseError (k : ℕ) : ℝ :=
  (olderLength k : ℝ) - ∑ j ∈ range k, (clock j : ℝ)/(blockStage (k-(j+1))).1

theorem clock_recurrence (k : ℕ) :
    (clock (k+1) : ℝ) = (clock k : ℝ) +
      (∑ j ∈ range k, (clock j : ℝ)/(blockStage (k-(j+1))).1) + phaseError k := by
  rw [clock_step, Nat.cast_add, phaseError]
  ring

theorem phaseError_bound (k : ℕ) : |phaseError k| ≤ 6 * (k + 1 : ℝ)^3 := by
  classical
  have ho : (originCount k : ℝ) ≤ 1 := by
    exact_mod_cast (card_filter_le (range 1) (fun i => VisitedInPass (phaseState k) i)).trans
      (by rw [card_range])
  have hone (j : ℕ) (hj : j ∈ range k) :
      |(blockVisitCount j (k-(j+1)) : ℝ) - (clock j : ℝ)/(blockStage (k-(j+1))).1| ≤
        5 * (k+1 : ℝ)^2 := by
    let t := k-(j+1)
    let m := (blockStage t).1
    have ht : (t : ℝ) + 2 ≤ (k : ℝ) + 1 := by
      have hj' := mem_range.mp hj
      exact_mod_cast (show t+2 ≤ k+1 by dsimp [t]; omega)
    have hdef : (phaseDeficit j : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (phase_deficit_bound j).trans (mem_range.mp hj).le
    have hm : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 1 ≤ m from (by decide : 1 ≤ 2).trans (stage_spec t).1)
    have hterm : (phaseDeficit j : ℝ)/(m : ℝ) ≤ (k : ℝ) :=
      (div_le_self (by positivity) hm).trans hdef
    have hv := block_count_error j t
    have hf : (clock j : ℝ)/(m : ℝ) =
        (freshLength j : ℝ)/(m : ℝ) + (phaseDeficit j : ℝ)/(m : ℝ) := by
      rw [clock, Nat.cast_add, add_div]
    have hb : 3 * ((t : ℝ)+1) * ((t : ℝ)+2) ≤ 3 * ((k : ℝ)+1)^2 := by
      rw [pow_two, mul_assoc]
      have hsub : (t : ℝ)+1 ≤ (k : ℝ)+1 := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul hsub ht (by positivity) (by positivity)) (by norm_num)
    change |(blockVisitCount j t : ℝ) - _| ≤ _
    rw [hf, ← sub_sub]
    calc
      _ ≤ |(blockVisitCount j t : ℝ) - (freshLength j : ℝ)/m| + |(phaseDeficit j : ℝ)/m| :=
        abs_sub _ _
      _ ≤ (3*(t+1)*(t+2)+1 : ℝ) + k := add_le_add hv (by rwa [abs_of_nonneg (by positivity)])
      _ ≤ _ := by nlinarith [show (0 : ℝ) ≤ (k : ℝ)^2 by positivity]
  unfold phaseError
  rw [older_length_partition, Nat.cast_add, Nat.cast_sum, add_sub_assoc, ← sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ originCount k)]
  have hs := (abs_sum_le_sum_abs (fun j => (blockVisitCount j (k-(j+1)) : ℝ) -
    (clock j : ℝ)/(blockStage (k-(j+1))).1) (range k)).trans (sum_le_sum hone)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  have hp : (0 : ℝ) ≤ (k : ℝ)^3 := by positivity
  nlinarith [sq_nonneg (k : ℝ)]


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset Set

noncomputable def weight (t : ℕ) : ℝ := ((blockStage t).1 : ℝ)⁻¹

theorem weight_nonneg (t : ℕ) : 0 ≤ weight t := by
  unfold weight
  positivity

theorem weight_le_half (t : ℕ) : weight t ≤ 1/2 := by
  have hm : (2 : ℝ) ≤ (blockStage t).1 := by exact_mod_cast (stage_spec t).1
  unfold weight
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hm

theorem weight_le_third {t : ℕ} (ht : 2 ≤ t) : weight t ≤ 1/3 := by
  have hm : 3 ≤ (blockStage t).1 := by
    have h := (stage_spec t).1
    by_contra! hc
    have he : (blockStage t).1 = 2 := by omega
    have hb := (stage_triangular_bounds t).2
    rw [he] at hb
    norm_num [Nat.choose] at hb
    omega
  unfold weight
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)

noncomputable def characteristic (x : ℝ) : ℝ := x + ∑' t, weight t * x^(t+2)

theorem characteristic_summable {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    Summable (fun t => weight t * x^(t+2)) := by
  refine (summable_geometric_of_lt_one hx₀ hx₁).of_nonneg_of_le
    (fun n => mul_nonneg (weight_nonneg n) (pow_nonneg hx₀ _)) fun n => ?_
  rw [pow_add]
  have hx₂ : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ hx₀ hx₁.le 2
  calc
    _ ≤ 1 * (x^n * x^2) := mul_le_mul_of_nonneg_right (by linarith [weight_le_half n]) (by positivity)
    _ ≤ x^n := by rw [one_mul]; exact mul_le_of_le_one_right (by positivity) hx₂

theorem characteristic_strictMono :
    StrictMonoOn characteristic (Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  unfold characteristic
  have huv := (characteristic_summable ha.1 ha.2).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 hab.le _) (weight_nonneg n))
    (characteristic_summable hb.1 hb.2)
  linarith

private theorem continuous_characteristic :
    ContinuousOn characteristic (Icc (0 : ℝ) (61/100)) := by
  unfold characteristic
  apply continuousOn_id.add
  refine continuousOn_tsum (u := fun n : ℕ => (61/100 : ℝ)^n)
    (fun n => (continuous_const.mul (continuous_id.pow (n+2))).continuousOn)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  intro n x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg n) (pow_nonneg hx.1 _))]
  have hpow := pow_le_pow_left₀ hx.1 hx.2 (n+2)
  calc
    _ ≤ (1 : ℝ) * (61/100 : ℝ)^(n+2) := mul_le_mul
      (by linarith [weight_le_half n]) hpow (pow_nonneg hx.1 _) (by norm_num)
    _ ≤ _ := by rw [one_mul, pow_add]; exact mul_le_of_le_one_right (by positivity) (by norm_num)

private theorem characteristic_zero : characteristic 0 = 0 := by
  simp [characteristic]

private theorem characteristic_past_one : 1 < characteristic (61/100) := by
  have hp := (characteristic_summable (x := 61/100) (by norm_num) (by norm_num)).sum_le_tsum
    (range 5) (fun n _ => mul_nonneg (weight_nonneg n) (by positivity))
  have hfinite : 1 < (61/100 : ℝ) +
      ∑ n ∈ range 5, weight n * (61/100 : ℝ)^(n+2) := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
    norm_num [weight, blockStage]
  unfold characteristic
  linarith

/-- The unique characteristic root in the radius of convergence. -/
theorem characteristic_root :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 61/100 ∧ characteristic ρ = 1 ∧
      ∀ x ∈ Ico (0 : ℝ) 1, characteristic x = 1 → x = ρ := by
  have hmem : (1 : ℝ) ∈ Icc (characteristic 0) (characteristic (61/100)) := by
    exact ⟨by rw [characteristic_zero]; norm_num, characteristic_past_one.le⟩
  obtain ⟨ρ, hρ, he⟩ := intermediate_value_Icc (by norm_num) continuous_characteristic hmem
  have hlo : 0 < ρ := by
    refine lt_of_le_of_ne hρ.1 fun hn => ?_
    rw [← hn, characteristic_zero] at he
    norm_num at he
  have hhi : ρ < 61/100 := by
    refine lt_of_le_of_ne hρ.2 fun hn => ?_
    rw [hn] at he
    linarith [characteristic_past_one]
  exact ⟨ρ, hlo, hhi, he, fun x hx h => characteristic_strictMono.injOn hx
    ⟨hlo.le, by linarith⟩ (h.trans he.symm)⟩


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset

/-- Summing a renewal recurrence with the successive tail weights turns
the convolution into the partial sum of its forcing sequence. The forcing
at index zero includes the initial value. -/
theorem tail_balance (v p q f : ℕ → ℝ)
    (hq : q 0 = 1) (hstart : v 0 = f 0)
    (htail : ∀ j, p (j + 1) + q (j + 1) = q j)
    (hrec : ∀ n, v (n + 1) = f (n + 1) +
      ∑ j ∈ range (n + 1), p (j + 1) * v (n - j)) :
    ∀ n, ∑ j ∈ range (n + 1), q j * v (n - j) = ∑ j ∈ range (n + 1), f j := by
  intro n
  induction n with
  | zero => simpa [hq] using hstart
  | succ n ih =>
    have hexpand : ∑ j ∈ range (n + 1 + 1), q j * v (n + 1 - j) =
        v (n + 1) + ∑ j ∈ range (n + 1), q (j + 1) * v (n - j) := by
      rw [sum_range_succ' (fun j => q j * v (n + 1 - j))]
      simp only [hq, Nat.sub_zero, one_mul, Nat.add_sub_add_right]
      ring
    rw [hexpand, hrec, add_assoc, ← sum_add_distrib]
    simp_rw [← add_mul, htail]
    rw [ih, sum_range_succ f (n + 1)]
    ring

/-- A coefficient error obeying a lagged recurrence contracts in the
exponentially weighted supremum norm when the lagged weights sum to less
than one in that norm. -/
theorem geometric_error (d q g : ℕ → ℝ) {η κ G : ℝ}
    (hη : 0 < η) (hκ : κ < 1) (hG : 0 ≤ G)
    (hq : ∀ j, 0 ≤ q j)
    (hmass : ∀ n, ∑ j ∈ range n, q (j + 1) / η ^ (j + 1) ≤ κ)
    (hforce : ∀ n, |g n| ≤ G * η ^ n)
    (hrec : ∀ n, d n = g n - ∑ j ∈ range n, q (j + 1) * d (n - (j + 1))) :
    ∀ n, |d n| ≤ (G / (1 - κ)) * η ^ n := by
  let M : ℝ := G / (1 - κ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hscale : M * (1 - κ) = G := div_mul_cancel₀ _ (by linarith)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hrec]
    calc
      _ ≤ |g n| + |∑ j ∈ range n, q (j + 1) * d (n - (j + 1))| := abs_sub _ _
      _ ≤ |g n| + ∑ j ∈ range n, q (j + 1) * |d (n - (j + 1))| := by
        apply add_le_add (le_refl _)
        convert abs_sum_le_sum_abs (fun j => q (j + 1) * d (n - (j + 1))) (range n) using 1
        apply sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (hq _)]
      _ ≤ G * η ^ n + ∑ j ∈ range n, q (j + 1) * (M * η ^ (n - (j + 1))) := by
        apply add_le_add (hforce n)
        apply sum_le_sum
        intro j hj
        have hjn := mem_range.mp hj
        exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (hq _)
      _ = G * η ^ n + (M * η ^ n) * ∑ j ∈ range n, q (j + 1) / η ^ (j + 1) := by
        rw [mul_sum]
        congr 1
        apply sum_congr rfl
        intro j hj
        have hjn := mem_range.mp hj
        have hp : η ^ n = η ^ (n - (j + 1)) * η ^ (j + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (show j + 1 ≤ n by omega)]
        rw [hp]
        field_simp
      _ ≤ G * η ^ n + (M * η ^ n) * κ :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hmass n) (by positivity))
      _ = M * η ^ n := by rw [← hscale]; ring


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset

/-- Coefficient of lag `j+1` after dividing the clock by the main exponential. -/
noncomputable def lagWeight (ρ : ℝ) : ℕ → ℝ
  | 0 => ρ
  | j+1 => weight j * ρ^(j+2)

noncomputable def renewalTail (ρ : ℝ) (j : ℕ) : ℝ := ∑' i, lagWeight ρ (i+j)

noncomputable def scaledClock (ρ : ℝ) (n : ℕ) : ℝ := (clock n : ℝ) * ρ^n

noncomputable def scaledForcing (ρ : ℝ) : ℕ → ℝ
  | 0 => (clock 0 : ℝ)
  | n+1 => phaseError n * ρ^(n+1)

theorem lagWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) : 0 ≤ lagWeight ρ n := by
  cases n with
  | zero => exact hρ
  | succ n => exact mul_nonneg (weight_nonneg n) (pow_nonneg hρ _)

theorem lagWeight_summable {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) : Summable (lagWeight ρ) := by
  apply (summable_nat_add_iff 1).mp
  exact characteristic_summable h₀ h₁

theorem renewalTail_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) : 0 ≤ renewalTail ρ j :=
  tsum_nonneg fun i => lagWeight_nonneg hρ (i+j)

theorem renewalTail_zero {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (hroot : characteristic ρ = 1) :
    renewalTail ρ 0 = 1 := by
  unfold renewalTail
  simp only [Nat.add_zero]
  exact (lagWeight_summable h₀ h₁).tsum_eq_zero_add.trans hroot

theorem renewalTail_step {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (j : ℕ) :
    lagWeight ρ j + renewalTail ρ (j+1) = renewalTail ρ j := by
  have hshift := (summable_nat_add_iff j).mpr (lagWeight_summable h₀ h₁)
  unfold renewalTail
  rw [hshift.tsum_eq_zero_add, Nat.zero_add]
  simp only [Nat.add_assoc, Nat.add_comm 1 j]

private theorem clock_recurrence_by_age (n : ℕ) :
    (clock (n+1) : ℝ) = (clock n : ℝ) +
      (∑ j ∈ range n, weight j * (clock (n-(j+1)) : ℝ)) + phaseError n := by
  rw [clock_recurrence]
  congr 2
  rw [← sum_range_reflect (fun j => weight j * (clock (n-(j+1)) : ℝ)) n]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show n-1-j = n-(j+1) by omega,
    show n-(n-(j+1)+1) = j by omega, weight, div_eq_mul_inv, mul_comm]

theorem scaledClock_recurrence (ρ : ℝ) (n : ℕ) :
    scaledClock ρ (n + 1) = scaledForcing ρ (n + 1) +
      ∑ j ∈ range (n + 1), lagWeight ρ j * scaledClock ρ (n-j) := by
  rw [scaledClock, clock_recurrence_by_age, sum_range_succ']
  simp only [lagWeight, scaledForcing, Nat.sub_zero]
  rw [add_mul, add_mul, sum_mul]
  have hs : ρ * scaledClock ρ n = (clock n : ℝ) * ρ^(n+1) := by
    rw [scaledClock, pow_succ]
    ring
  rw [hs]
  have hconv : (∑ j ∈ range n, weight j * (clock (n-(j+1)) : ℝ) * ρ^(n+1)) =
      ∑ j ∈ range n, weight j * ρ^(j+2) * scaledClock ρ (n-(j+1)) := by
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [scaledClock, show n+1 = j+2 + (n-(j+1)) by omega, pow_add]
    ring
  rw [hconv]
  ring

theorem scaledClock_balance {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1)
    (hroot : characteristic ρ = 1) (n : ℕ) :
    (∑ j ∈ range (n+1), renewalTail ρ j * scaledClock ρ (n-j)) =
      ∑ j ∈ range (n+1), scaledForcing ρ j := by
  let p := fun j => lagWeight ρ (j-1)
  exact tail_balance (scaledClock ρ) p (renewalTail ρ) (scaledForcing ρ)
    (renewalTail_zero h₀ h₁ hroot) (by simp [scaledClock, scaledForcing])
    (fun j => renewalTail_step h₀ h₁ j) (scaledClock_recurrence ρ) n


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset

/-- A geometric majorant for all lags at and beyond a given index. -/
theorem renewalTail_geometric {ρ c B : ℝ} (hρ : 0 ≤ ρ) (hcap : ρ ≤ c)
    (hc : c < 1) (hB : 0 ≤ B) (j : ℕ) (hW : ∀ i, weight (i+j) ≤ B) :
    renewalTail ρ (j+1) ≤ B*c^(j+2)/(1-c) := by
  have hc₀ : 0 ≤ c := hρ.trans hcap
  have hρ₁ : ρ < 1 := hcap.trans_lt hc
  have hs := (summable_nat_add_iff (j+1)).mpr (lagWeight_summable hρ hρ₁)
  have hg := (summable_geometric_of_lt_one hc₀ hc).mul_left (B*c^(j+2))
  unfold renewalTail
  calc
    _ ≤ ∑' i : ℕ, (B*c^(j+2)) * c^i := hs.tsum_le_tsum (fun i => by
      rw [show i+(j+1) = i+j+1 by omega, lagWeight,
        show i+j+2 = j+2+i by omega, pow_add, ← mul_assoc]
      apply mul_le_mul
      · exact mul_le_mul (hW i) (pow_le_pow_left₀ hρ hcap _) (pow_nonneg hρ _) hB
      · exact pow_le_pow_left₀ hρ hcap _
      · positivity
      · exact mul_nonneg hB (pow_nonneg hc₀ _)) hg
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hc₀ hc, div_eq_mul_inv]

/-- The geometric tail, with the first two lag coefficients accounted for
at their larger weight of one half. -/
private theorem renewalTail_with_corrections {ρ : ℝ} (hρ : 0 ≤ ρ) (hcap : ρ ≤ 61/100) (j : ℕ) :
    renewalTail ρ (j+1) ≤
      (61/100 : ℝ)^(j+2)/(3*(1-61/100)) +
        (if j = 0 then ((61/100 : ℝ)^2+(61/100 : ℝ)^3)/6 else 0) +
        (if j = 1 then (61/100 : ℝ)^3/6 else 0) := by
  let c : ℝ := 61/100
  have hc : ρ < 1 := hcap.trans_lt (by norm_num)
  have hg (k : ℕ) (hk : 2 ≤ k) :
      renewalTail ρ (k+1) ≤ c^(k+2)/(3*(1-c)) := by
    have h := renewalTail_geometric hρ hcap (B := (1/3 : ℝ)) (by norm_num) (by norm_num) k
      (fun i => weight_le_third (by omega))
    convert h using 1
    dsimp [c]
    ring
  have h0 : lagWeight ρ 1 ≤ c^2/2 := by
    change weight 0 * ρ^2 ≤ _
    have hh := mul_le_mul (weight_le_half 0) (pow_le_pow_left₀ hρ (show ρ≤c from hcap) 2)
      (pow_nonneg hρ _) (by norm_num)
    exact hh.trans_eq (by ring)
  have h1 : lagWeight ρ 2 ≤ c^3/2 := by
    change weight 1 * ρ^3 ≤ _
    have hh := mul_le_mul (weight_le_half 1) (pow_le_pow_left₀ hρ (show ρ≤c from hcap) 3)
      (pow_nonneg hρ _) (by norm_num)
    exact hh.trans_eq (by ring)
  have hs₂ := renewalTail_step hρ hc 2
  have hs₁ := renewalTail_step hρ hc 1
  have hq := hg 2 (by decide)
  rcases j with _ | j
  · simp only [Nat.zero_ne_one, if_false, add_zero]
    norm_num [c] at *
    linarith
  · rcases j with _ | j
    · norm_num [c] at *
      linarith
    · have hh := hg (j+2) (by omega)
      simpa using hh

private theorem weighted_geometric_eq (c η : ℝ) (hc : c ≠ 1) (hη : η ≠ 0) (j : ℕ) :
    c^(j+2)/(3*(1-c))/η^(j+1) = (c^2/(3*(1-c)*η))*(c/η)^j := by
  rw [pow_add c, pow_succ η, div_pow]
  field_simp [sub_ne_zero.mpr (Ne.symm hc), hη]

theorem renewalTail_weighted_mass {ρ : ℝ} (hρ : 0 ≤ ρ) (hcap : ρ ≤ 61/100) (n : ℕ) :
    ∑ j ∈ range n, renewalTail ρ (j+1) / (100/101 : ℝ)^(j+1) ≤ 49/50 := by
  let c : ℝ := 61/100
  let η : ℝ := 100/101
  let A : ℝ := c^2/(3*(1-c)*η)
  let U : ℝ := (c^2+c^3)/(6*η)
  let V : ℝ := c^3/(6*η^2)
  let g : ℝ := c/η
  have hη : 0 < η := by norm_num [η]
  have hstep (j : ℕ) :
      renewalTail ρ (j+1) / η^(j+1) ≤ A*g^j + (if j = 0 then U else 0) + (if j = 1 then V else 0) := by
    refine (div_le_div_of_nonneg_right (renewalTail_with_corrections hρ hcap j) (by positivity)).trans_eq ?_
    change (c^(j+2)/(3*(1-c)) + (if j = 0 then (c^2+c^3)/6 else 0) +
        (if j = 1 then c^3/6 else 0)) / η^(j+1) = _
    rw [add_div, add_div]
    have hgeom : c^(j+2)/(3*(1-c))/η^(j+1) = A*g^j :=
      weighted_geometric_eq c η (by norm_num [c]) hη.ne' j
    rw [hgeom]
    by_cases h0 : j = 0
    · subst j
      norm_num [U, η]
    · by_cases h1 : j = 1
      · subst j
        norm_num [V, η]
      · simp [h0, h1]
  have hmain : ∑ j ∈ range n, A*g^j ≤ A/(1-g) := by
    have hg₀ : 0 ≤ g := by norm_num [g, c, η]
    have hg₁ : g < 1 := by norm_num [g, c, η]
    have hs := (summable_geometric_of_lt_one hg₀ hg₁).mul_left A
    have hA : 0 ≤ A := by norm_num [A, c, η]
    have h := hs.sum_le_tsum (range n) (fun j _ => mul_nonneg hA (pow_nonneg hg₀ j))
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hg₀ hg₁, ← div_eq_mul_inv] at h
  have first (a : ℕ) (X : ℝ) (hX : 0 ≤ X) :
      ∑ j ∈ range n, (if j = a then X else 0) ≤ X := by
    rw [sum_ite_eq']
    split <;> linarith
  have hu := first 0 U (by norm_num [U, c, η])
  have hv := first 1 V (by norm_num [V, c, η])
  have hh := sum_le_sum (s := range n) fun j _ => hstep j
  rw [sum_add_distrib, sum_add_distrib] at hh
  change (∑ j ∈ range n, renewalTail ρ (j+1) / η^(j+1)) ≤ _
  have hf : A/(1-g)+U+V ≤ 49/50 := by norm_num [A, g, U, V, c, η]
  exact hh.trans ((add_le_add (add_le_add hmain hu) hv).trans hf)


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

theorem polynomial_geometric_summable {r : ℝ} (h₀ : 0 < r) (h₁ : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^3 * r^n) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3
    (by rwa [Real.norm_eq_abs, abs_of_pos h₀])
  have hshift := ((summable_nat_add_iff 1).mpr hs).mul_left r⁻¹
  apply hshift.congr
  intro n
  rw [Nat.cast_add, Nat.cast_one, pow_succ r n]
  field_simp [h₀.ne']

noncomputable def polynomialGeometricSum (r : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ)+1)^3 * r^n

theorem polynomial_geometric_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ polynomialGeometricSum r := tsum_nonneg fun _ => by positivity

theorem polynomial_geometric_bound {r : ℝ} (h₀ : 0 < r) (h₁ : r < 1) (n : ℕ) :
    ((n : ℝ)+1)^3 * r^n ≤ polynomialGeometricSum r := by
  unfold polynomialGeometricSum
  simpa using (polynomial_geometric_summable h₀ h₁).sum_le_tsum {n} (fun j _ => by positivity)

theorem forcing_abs_summable {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    Summable (fun n => |scaledForcing ρ n|) := by
  apply (summable_nat_add_iff 1).mp
  have hs := (polynomial_geometric_summable h₀ h₁).mul_left (6*ρ)
  apply hs.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
  rw [scaledForcing, abs_mul, abs_of_nonneg (pow_nonneg h₀.le _), pow_succ]
  exact (mul_le_mul_of_nonneg_right (phaseError_bound n) (by positivity)).trans_eq (by ring)

theorem forcing_summable {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) : Summable (scaledForcing ρ) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using forcing_abs_summable h₀ h₁

theorem forcing_tail_bound {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (n : ℕ) :
    ∑' i : ℕ, |scaledForcing ρ (i+(n+1))| ≤
      (6*ρ*polynomialGeometricSum ρ) * ((n : ℝ)+1)^3 * ρ^n := by
  have hs := (summable_nat_add_iff (n+1)).mpr (forcing_abs_summable h₀ h₁)
  let B := 6*ρ*((n:ℝ)+1)^3*ρ^n
  have hg := (polynomial_geometric_summable h₀ h₁).mul_left B
  calc
    _ ≤ ∑' i : ℕ, B * (((i : ℝ)+1)^3 * ρ^i) := hs.tsum_le_tsum (fun i => by
      rw [Nat.add_succ, scaledForcing, abs_mul, abs_of_nonneg (pow_nonneg h₀.le _)]
      have hc : (i : ℝ) + n + 1 ≤ ((n : ℝ)+1)*((i : ℝ)+1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (Nat.cast_nonneg i)]
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (i : ℝ)+n+1) hc 3
      calc
        _ ≤ 6 * ((i : ℝ)+n+1)^3 * ρ^(i+n+1) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg h₀.le _)
          simpa only [Nat.cast_add] using phaseError_bound (i+n)
        _ ≤ (6 * (((n : ℝ)+1)*((i : ℝ)+1))^3) * ρ^(i+n+1) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
        _ = _ := by
          rw [pow_succ ρ (i+n), pow_add ρ i n]
          dsimp [B]
          ring) hg
    _ = _ := by
      rw [tsum_mul_left]
      unfold polynomialGeometricSum
      dsimp [B]
      ring

theorem renewalTail_summable {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) : Summable (renewalTail ρ) := by
  apply (summable_nat_add_iff 1).mp
  have hs := (summable_geometric_of_lt_one h₀.le h₁).mul_left (ρ^2/(2*(1-ρ)))
  apply hs.of_nonneg_of_le (fun j => renewalTail_nonneg h₀.le (j+1)) (fun j => ?_)
  have he := renewalTail_geometric h₀.le le_rfl h₁ (B := (1/2 : ℝ)) (by norm_num) j
    (fun i => weight_le_half _)
  rw [pow_add ρ j 2] at he
  exact he.trans_eq (by field_simp [show 1-ρ ≠ 0 by linarith])

theorem renewalTail_sum_bound {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (n : ℕ) :
    ∑' i : ℕ, renewalTail ρ (i+(n+1)) ≤ (ρ^2/(2*(1-ρ)^2))*ρ^n := by
  have hs := (summable_nat_add_iff (n+1)).mpr (renewalTail_summable h₀ h₁)
  let B := ρ^(n+2)/(2*(1-ρ))
  have hg := (summable_geometric_of_lt_one h₀.le h₁).mul_left B
  calc
    _ ≤ ∑' i : ℕ, B*ρ^i := hs.tsum_le_tsum (fun i => by
      rw [show i+(n+1) = (i+n)+1 by omega]
      have he := renewalTail_geometric h₀.le le_rfl h₁ (B := (1/2 : ℝ)) (by norm_num) (i+n)
        (fun j => weight_le_half _)
      rw [show i+n+2 = n+2+i by omega, pow_add] at he
      exact he.trans_eq (by dsimp [B]; field_simp [show 1-ρ ≠ 0 by linarith])) hg
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one h₀.le h₁]
      dsimp [B]
      rw [pow_add ρ n 2]
      field_simp [show 1-ρ ≠ 0 by linarith]


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset Filter
open scoped Topology

noncomputable def leadingCoefficient (ρ : ℝ) : ℝ :=
  (∑' j, scaledForcing ρ j) / (∑' j, renewalTail ρ j)

private theorem tail_total_positive {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hroot : characteristic ρ = 1) :
    0 < ∑' j, renewalTail ρ j := by
  have h := (renewalTail_summable h₀ h₁).sum_le_tsum {0} (fun j _ => renewalTail_nonneg h₀.le j)
  rw [sum_singleton, renewalTail_zero h₀.le h₁ hroot] at h
  linarith

private theorem forcing_tail_abs {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (n : ℕ) :
    |∑' i, scaledForcing ρ (i+(n+1))| ≤
      (6*ρ*polynomialGeometricSum ρ) * ((n : ℝ)+1)^3 * ρ^n := by
  have h := (summable_nat_add_iff (n+1)).mpr (forcing_abs_summable h₀ h₁)
  have he : |∑' i, scaledForcing ρ (i+(n+1))| ≤ ∑' i, |scaledForcing ρ (i+(n+1))| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := fun i => scaledForcing ρ (i+(n+1)))
        (by simpa only [Real.norm_eq_abs] using h))
  exact he.trans (forcing_tail_bound h₀ h₁ n)

private theorem clock_le_partial_forcing {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hroot : characteristic ρ = 1) (n : ℕ) :
    scaledClock ρ n ≤ ∑ j ∈ range (n+1), scaledForcing ρ j := by
  have h := scaledClock_balance h₀.le h₁ hroot n
  rw [sum_range_succ', renewalTail_zero h₀.le h₁ hroot, Nat.sub_zero, one_mul] at h
  rw [← h]
  apply le_add_of_nonneg_left
  exact sum_nonneg fun j _ => mul_nonneg (renewalTail_nonneg h₀.le _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h₀.le _))

private theorem clock_not_polynomial (A : ℝ) (hA : 0 ≤ A) :
    ¬ ∀ n, (clock n : ℝ) ≤ A * ((n : ℝ)+1)^3 := by
  intro hb
  have hlim : Tendsto (fun n : ℕ => (A*1000) * (((n : ℝ)+1)^3 * (4/5 : ℝ)^n))
      atTop (𝓝 0) := by
    exact ((polynomial_geometric_summable (r := 4/5) (by norm_num) (by norm_num)).mul_left
      (A*1000)).tendsto_atTop_zero
  have hf (n : ℕ) : (82 : ℝ) ≤ (A*1000) * (((n : ℝ)+1)^3 * (4/5 : ℝ)^n) := by
    have hg := freshLength_lower_bound n
    have hc : (freshLength (9+2*n) : ℝ) ≤ (clock (9+2*n) : ℝ) := by
      exact_mod_cast (Nat.le_add_right (freshLength (9+2*n)) (phaseDeficit (9+2*n)))
    have hpol : (((9+2*n : ℕ) : ℝ)+1)^3 ≤ 1000*((n : ℝ)+1)^3 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ ((9+2*n : ℕ) : ℝ)+1)
        (show (((9+2*n : ℕ) : ℝ)+1) ≤ 10*((n : ℝ)+1) by push_cast; linarith) 3
      simpa only [mul_pow, show (10 : ℝ)^3 = 1000 by norm_num] using hh
    have ht := ((hg.trans hc).trans (hb (9+2*n))).trans (mul_le_mul_of_nonneg_left hpol hA)
    have hscale := mul_le_mul_of_nonneg_right ht (show 0 ≤ (4/5 : ℝ)^n by positivity)
    rw [mul_assoc (82 : ℝ), ← mul_pow, show (5/4 : ℝ)*(4/5) = 1 by norm_num, one_pow, mul_one] at hscale
    exact hscale.trans_eq (by ring)
  have bad := ge_of_tendsto hlim (Eventually.of_forall hf)
  norm_num at bad

private theorem leadingCoefficient_positive {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hroot : characteristic ρ = 1) : 0 < leadingCoefficient ρ := by
  by_contra! hC
  have hμ := tail_total_positive h₀ h₁ hroot
  have hS : ∑' j, scaledForcing ρ j ≤ 0 := by
    have he : leadingCoefficient ρ * (∑' j, renewalTail ρ j) = ∑' j, scaledForcing ρ j :=
      div_mul_cancel₀ _ hμ.ne'
    rw [← he]
    exact mul_nonpos_of_nonpos_of_nonneg hC hμ.le
  let A := 6*ρ*polynomialGeometricSum ρ
  have hA : 0 ≤ A :=
    mul_nonneg (by positivity) (polynomial_geometric_nonneg h₀.le)
  apply clock_not_polynomial A hA
  intro n
  have hpartial := (forcing_summable h₀ h₁).sum_add_tsum_nat_add (n+1)
  have hb : scaledClock ρ n ≤ |∑' i, scaledForcing ρ (i+(n+1))| := by
    have hh := clock_le_partial_forcing h₀ h₁ hroot n
    linarith [neg_abs_le (∑' i, scaledForcing ρ (i+(n+1)))]
  exact le_of_mul_le_mul_right (hb.trans (forcing_tail_abs h₀ h₁ n)) (pow_pos h₀ _)

noncomputable def centeredForcing (ρ : ℝ) (n : ℕ) : ℝ :=
  -(∑' i, scaledForcing ρ (i+(n+1))) +
    leadingCoefficient ρ * ∑' i, renewalTail ρ (i+(n+1))

private theorem centered_recurrence {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hroot : characteristic ρ = 1) (n : ℕ) :
    scaledClock ρ n - leadingCoefficient ρ =
      centeredForcing ρ n - ∑ j ∈ range n, renewalTail ρ (j+1) *
        (scaledClock ρ (n-(j+1)) - leadingCoefficient ρ) := by
  have hμ := tail_total_positive h₀ h₁ hroot
  have hq := (renewalTail_summable h₀ h₁).sum_add_tsum_nat_add (n+1)
  have hf := (forcing_summable h₀ h₁).sum_add_tsum_nat_add (n+1)
  have hb := scaledClock_balance h₀.le h₁ hroot n
  have hq₀ := renewalTail_zero h₀.le h₁ hroot
  rw [sum_range_succ', hq₀] at hq
  rw [sum_range_succ', hq₀, Nat.sub_zero, one_mul] at hb
  have hC : (leadingCoefficient ρ) * (∑' j, renewalTail ρ j) =
      ∑' j, scaledForcing ρ j := div_mul_cancel₀ _ hμ.ne'
  rw [← hq, ← hf] at hC
  unfold centeredForcing
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul]
  linarith

private theorem forcing_geometric_bound {ρ : ℝ} (h₀ : 0 < ρ) (hcap : ρ < 61/100)
    (hroot : characteristic ρ = 1) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ n, |centeredForcing ρ n| ≤ G * (100/101 : ℝ)^n := by
  let η : ℝ := 100/101
  have hη : 0 < η := by norm_num [η]
  have hρη : ρ < η := hcap.trans (by norm_num [η])
  have h₁ : ρ < 1 := hcap.trans (by norm_num)
  have hx₀ : 0 < ρ/η := div_pos h₀ hη
  have hx₁ : ρ/η < 1 := (div_lt_one hη).mpr hρη
  have hC := leadingCoefficient_positive h₀ h₁ hroot
  let A := 6*ρ*polynomialGeometricSum ρ
  let B := (ρ^2/(2*(1-ρ)^2))
  have hA : 0 ≤ A := mul_nonneg (by positivity) (polynomial_geometric_nonneg h₀.le)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A * polynomialGeometricSum (ρ/η) + leadingCoefficient ρ * B,
    add_nonneg (mul_nonneg hA (polynomial_geometric_nonneg hx₀.le)) (mul_nonneg hC.le hB), fun n => ?_⟩
  have hn : ((n : ℝ)+1)^3 * ρ^n ≤ polynomialGeometricSum (ρ/η) * η^n := by
    have hb := mul_le_mul_of_nonneg_right (polynomial_geometric_bound hx₀ hx₁ n) (pow_nonneg hη.le n)
    rwa [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hη.ne'] at hb
  have hsum : 0 ≤ ∑' i, renewalTail ρ (i+(n+1)) := tsum_nonneg fun i => renewalTail_nonneg h₀.le _
  unfold centeredForcing
  calc
    _ ≤ |∑' i, scaledForcing ρ (i+(n+1))| + leadingCoefficient ρ * ∑' i, renewalTail ρ (i+(n+1)) := by
      simpa only [abs_neg, abs_of_nonneg (mul_nonneg hC.le hsum)] using
        abs_add_le (-(∑' i, scaledForcing ρ (i+(n+1))))
          (leadingCoefficient ρ * ∑' i, renewalTail ρ (i+(n+1)))
    _ ≤ A * (((n : ℝ)+1)^3 * ρ^n) + leadingCoefficient ρ * (B * ρ^n) :=
      add_le_add ((forcing_tail_abs h₀ h₁ n).trans_eq (by dsimp [A]; ring))
        (mul_le_mul_of_nonneg_left (renewalTail_sum_bound h₀ h₁ n) hC.le)
    _ ≤ (A * polynomialGeometricSum (ρ/η) + leadingCoefficient ρ * B) * η^n := by
      rw [add_mul]
      simp only [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hn hA)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le hρη.le n) hB) hC.le)

theorem clock_asymptotic {ρ : ℝ} (h₀ : 0 < ρ) (hcap : ρ < 61/100)
    (hroot : characteristic ρ = 1) :
    ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
      ∀ n, |(clock n : ℝ) - C * ρ⁻¹ ^ n| ≤ M * ((100/101 : ℝ)/ρ)^n := by
  have h₁ : ρ < 1 := hcap.trans (by norm_num)
  obtain ⟨G, hG, hg⟩ := forcing_geometric_bound h₀ hcap hroot
  have hC := leadingCoefficient_positive h₀ h₁ hroot
  let η : ℝ := 100/101
  have hη : 0 < η := by norm_num [η]
  have he := geometric_error (fun n => scaledClock ρ n - leadingCoefficient ρ) (renewalTail ρ)
    (centeredForcing ρ) hη (show (49/50 : ℝ) < 1 by norm_num) hG
    (renewalTail_nonneg h₀.le) (renewalTail_weighted_mass h₀.le hcap.le) hg
    (centered_recurrence h₀ h₁ hroot)
  refine ⟨leadingCoefficient ρ, G/(1-49/50), hC, div_nonneg hG (by norm_num), fun n => ?_⟩
  calc
    _ = |(scaledClock ρ n - leadingCoefficient ρ)/ρ^n| := by
      rw [scaledClock, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ h₀.ne'), inv_pow, div_eq_mul_inv]
    _ = |scaledClock ρ n - leadingCoefficient ρ| / ρ^n := by rw [abs_div, abs_of_pos (pow_pos h₀ _)]
    _ ≤ (G/(1-49/50) * η^n)/ρ^n := div_le_div_of_nonneg_right (he n) (pow_nonneg h₀.le n)
    _ = _ := by rw [mul_div_assoc, ← div_pow]


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset Filter
open scoped Topology

private theorem scaled_limit {x : ℕ → ℝ} {C M growth σ : ℝ} (hGrowth : 1 < growth) (hσ : 1 < σ)
    (hσGrowth : σ < growth) (h : ∀ n, |x n - C * growth ^ n| ≤ M * σ ^ n) :
    Tendsto (fun n => x n / growth ^ n) atTop (𝓝 C) := by
  have hGrowth₀ : 0 < growth := by linarith
  have hσ₀ : 0 ≤ σ := by linarith
  have hq : σ / growth < 1 := (div_lt_one hGrowth₀).2 hσGrowth
  have hq₀ : 0 ≤ σ / growth := div_nonneg hσ₀ hGrowth₀.le
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero_norm (a := fun n => M * (σ / growth) ^ n) _
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).const_mul M)
  intro n
  simp only [Real.norm_eq_abs, abs_abs]
  rw [show x n / growth ^ n - C = (x n - C * growth ^ n) / growth ^ n by field_simp]
  rw [abs_div, abs_of_pos (pow_pos hGrowth₀ n), div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

private theorem scaled_shift {x : ℕ → ℝ} {C growth : ℝ} (hGrowth : 0 < growth)
    (h : Tendsto (fun n => x n / growth ^ n) atTop (𝓝 C)) :
    Tendsto (fun n => x (n + 1) / growth ^ n) atTop (𝓝 (growth * C)) := by
  have h' := ((tendsto_add_atTop_iff_nat 1).2 h).const_mul growth
  convert h' using 1
  ext n
  rw [pow_succ]
  field_simp

private theorem scaled_sum {x : ℕ → ℝ} {C M growth σ : ℝ} (hGrowth : 1 < growth) (hσ : 1 < σ)
    (hσGrowth : σ < growth) (hM : 0 ≤ M) (h : ∀ n, |x n - C * growth ^ n| ≤ M * σ ^ n) :
    Tendsto (fun n => (∑ j ∈ range n, x j) / growth ^ n) atTop (𝓝 (C / (growth - 1))) := by
  have hGrowthp : 0 < growth := by linarith
  have hσp : 0 < σ - 1 := by linarith
  let err := fun n => ∑ j ∈ range n, (x j - C * growth ^ j)
  have herr (n : ℕ) : |err n - 0 * growth ^ n| ≤ (M / (σ - 1)) * σ ^ n := by
    simp only [err, zero_mul, sub_zero]
    calc
      _ ≤ ∑ j ∈ range n, |x j - C * growth ^ j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range n, M * σ ^ j := sum_le_sum fun j _ => h j
      _ = M * ((σ ^ n - 1) / (σ - 1)) := by rw [← mul_sum, geom_sum_eq (by linarith : σ ≠ 1)]
      _ ≤ _ := by
        rw [← mul_div_assoc, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hσp.le
        gcongr
        linarith
  have hErr := scaled_limit hGrowth hσ hσGrowth herr
  have hinv : growth⁻¹ < 1 := inv_lt_one_of_one_lt₀ hGrowth
  have hgeom : Tendsto (fun n : ℕ => (∑ j ∈ range n, growth ^ j) / growth ^ n)
      atTop (𝓝 (1 / (growth - 1))) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ growth⁻¹) hinv).const_sub 1
    have ht := hh.div_const (growth - 1)
    convert ht using 1
    · ext n
      rw [geom_sum_eq (by linarith : growth ≠ 1), inv_pow]
      field_simp
    · simp
  convert hErr.add (hgeom.const_mul C) using 1
  · ext n
    simp only [err, sum_sub_distrib, ← mul_sum]
    ring
  · ring

/-- An exponentially accurate leading term for the phase clock gives both
published ratios, using the exact time and distance identities. -/
theorem limits_from_phase_clock (D L T b distance : ℕ → ℝ) {C M growth σ : ℝ}
    (hC : 0 < C) (hM : 0 ≤ M) (hσ : 1 < σ) (hσGrowth : σ < growth)
    (hD : ∀ n, |D n - C * growth ^ n| ≤ M * σ ^ n) (hb : ∀ n, |b n| ≤ M * σ ^ n)
    (hL : ∀ n, L n = D n - b n) (hT : ∀ n, T n = D (n+1) - D n)
    (hDistance : ∀ n, distance n = (∑ j ∈ range n, L j) + b (n+1) + 1) :
    Tendsto (fun n => L (n+1) / L n) atTop (𝓝 growth) ∧
    Tendsto (fun n => distance n / T n) atTop (𝓝 (1 / (growth - 1)^2)) := by
  have hGrowth : 1 < growth := hσ.trans hσGrowth
  have hGrowthp : 0 < growth := by linarith
  have hsub : 0 < growth - 1 := by linarith
  have hb' (n : ℕ) : |b n - 0 * growth ^ n| ≤ M * σ ^ n := by simpa using hb n
  have hL' (n : ℕ) : |L n - C * growth ^ n| ≤ (2*M) * σ ^ n := by
    rw [hL, sub_right_comm]
    calc
      _ ≤ |D n - C * growth ^ n| + |b n| := abs_sub _ _
      _ ≤ _ := by linarith [hD n, hb n]
  have dlim := scaled_limit hGrowth hσ hσGrowth hD
  have blim := scaled_limit hGrowth hσ hσGrowth hb'
  have llim := scaled_limit hGrowth hσ hσGrowth hL'
  have sl := scaled_sum hGrowth hσ hσGrowth (by positivity : 0 ≤ 2*M) hL'
  have tlim : Tendsto (fun n => T n / growth ^ n) atTop (𝓝 ((growth - 1) * C)) := by
    convert (scaled_shift hGrowthp dlim).sub dlim using 1
    · ext n
      rw [hT, sub_div]
    · ring
  have invlim : Tendsto (fun n : ℕ => (1 : ℝ) / growth ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ growth⁻¹) (inv_lt_one_of_one_lt₀ hGrowth)
  have distlim : Tendsto (fun n => distance n / growth ^ n) atTop (𝓝 (C / (growth - 1))) := by
    convert (sl.add (scaled_shift hGrowthp blim)).add invlim using 1
    · ext n
      rw [hDistance, add_div, add_div]
    · simp
  constructor
  · convert (scaled_shift hGrowthp llim).div llim hC.ne' using 1
    · ext n
      change L (n+1) / L n = (L (n+1) / growth ^ n) / (L n / growth ^ n)
      rw [div_div_div_cancel_right₀ (pow_ne_zero n hGrowthp.ne')]
    · field_simp
  · convert distlim.div tlim (mul_pos hsub hC).ne' using 1
    · ext n
      change distance n / T n = (distance n / growth ^ n) / (T n / growth ^ n)
      rw [div_div_div_cancel_right₀ (pow_ne_zero n hGrowthp.ne')]
    · field_simp


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset Filter
open scoped Topology

/-- The first write at cell zero belongs to the source's first run of ones. -/
def onesRunLength : ℕ → ℕ
  | 0 => 1 + freshLength 0
  | k+1 => freshLength (k+1)

noncomputable def followingMean (k : ℕ) : ℝ := (olderDistance k : ℝ) / olderLength k

/-- The source series after enumerating the lag indices in increasing order.
The two triangular inequalities in `stage_triangular_bounds` identify each
weight with the modulus used in the source's grouped sum. -/
noncomputable def sourceSeries (x : ℝ) : ℝ :=
  ∑' t, weight t * (1+x)⁻¹ ^ (t+1)

private theorem source_equation_iff {x : ℝ} (hx : 0 < x) :
    x = sourceSeries x ↔ characteristic ((1+x)⁻¹) = 1 := by
  let r := (1+x)⁻¹
  have hpos : 0 < 1+x := by linarith
  have hsum : characteristic r = r + r * sourceSeries x := by
    unfold characteristic sourceSeries
    change r + (∑' t, weight t * r^(t+2)) = r + r * ∑' t, weight t * r^(t+1)
    rw [← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ r (n+1)]
    ring
  have hmul : r*(1+x) = 1 := inv_mul_cancel₀ hpos.ne'
  change x = sourceSeries x ↔ characteristic r = 1
  rw [hsum, ← hmul]
  constructor
  · intro he
    rw [← he]
    ring
  · intro he
    have hr : 0 < r := inv_pos.mpr hpos
    nlinarith

private theorem deficit_exponential_bound {σ : ℝ} (hσ : 1 < σ) :
    ∃ M ≥ 0, ∀ n, |(phaseDeficit n : ℝ)| ≤ M*σ^n := by
  have hp : 0 < σ := zero_lt_one.trans hσ
  have hx₀ := inv_pos.mpr hp
  have hx₁ := inv_lt_one_of_one_lt₀ hσ
  refine ⟨polynomialGeometricSum σ⁻¹, polynomial_geometric_nonneg hx₀.le, fun n => ?_⟩
  have hb : (phaseDeficit n : ℝ) ≤ (n : ℝ) := by exact_mod_cast phase_deficit_bound n
  have hc : (n : ℝ) ≤ ((n : ℝ)+1)^3 := by
    have hbase : (1 : ℝ) ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n) (sq_nonneg ((n : ℝ)+1))]
  rw [abs_of_nonneg (by positivity)]
  have hd := mul_le_mul_of_nonneg_right (polynomial_geometric_bound hx₀ hx₁ n) (pow_nonneg hp.le n)
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow, mul_one] at hd
  exact hb.trans (hc.trans hd)

private theorem carousel_limits_at_root {ρ : ℝ} (hρ : 0 < ρ) (hcap : ρ < 61/100)
    (hroot : characteristic ρ = 1) :
    Tendsto (fun k => (onesRunLength (k+1) : ℝ) / onesRunLength k) atTop (𝓝 ρ⁻¹) ∧
      Tendsto followingMean atTop (𝓝 (1 / (ρ⁻¹-1)^2)) := by
  obtain ⟨C, M, hC, hM, hclock⟩ := clock_asymptotic hρ hcap hroot
  let σ : ℝ := (100/101 : ℝ)/ρ
  have hσ : 1 < σ := (one_lt_div hρ).mpr (hcap.trans (by norm_num))
  have hσ' : σ < ρ⁻¹ := by
    dsimp [σ]
    rw [inv_eq_one_div]
    exact div_lt_div_of_pos_right (by norm_num) hρ
  obtain ⟨M', hM', hb⟩ := deficit_exponential_bound hσ
  let N := M+M'
  obtain ⟨hL, hT⟩ := limits_from_phase_clock (fun k => (clock k : ℝ))
    (fun k => (freshLength k : ℝ)) (fun k => (olderLength k : ℝ))
    (fun k => (phaseDeficit k : ℝ)) (fun k => (olderDistance k : ℝ))
    hC (show 0 ≤ N from add_nonneg hM hM') hσ hσ'
    (fun n => (hclock n).trans (mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (by positivity)))
    (fun n => (hb n).trans (mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (by positivity)))
    (fun n => by rw [clock, Nat.cast_add]; ring)
    (fun n => by rw [clock_step, Nat.cast_add]; ring)
    (fun n => by rw [olderDistance_eq, Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_one])
  refine ⟨hL.congr' ?_, hT⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => omega
  | succ n => rfl

/-- Both limits posed for OEIS A398367, starting from the literal walker. -/
theorem a398367_phase_limits :
    ∃ x : ℝ, 0 < x ∧ x = sourceSeries x ∧
      (∀ y > 0, y = sourceSeries y → y = x) ∧
      Tendsto (fun k => (onesRunLength (k+1) : ℝ) / onesRunLength k) atTop (𝓝 (1+x)) ∧
      Tendsto followingMean atTop (𝓝 (1/x^2)) := by
  obtain ⟨ρ, h₀, hcap, hroot, huniq⟩ := characteristic_root
  let x := ρ⁻¹-1
  have hx : 0 < x := by
    have hh := one_lt_inv₀ (a := ρ)
    dsimp [x]
    exact sub_pos.mpr ((hh h₀).2 (hcap.trans (by norm_num)))
  have hLambda : 1+x = ρ⁻¹ := by dsimp [x]; ring
  have hback : (1+x)⁻¹ = ρ := by rw [hLambda, inv_inv]
  have he := carousel_limits_at_root h₀ hcap hroot
  refine ⟨x, hx, (source_equation_iff hx).mpr (by rw [hback]; exact hroot), ?_, ?_, he.2⟩
  · intro y hy hy'
    have hp : 1 < 1+y := by linarith
    have hyroot := (source_equation_iff hy).mp hy'
    have hyρ := huniq ((1+y)⁻¹) ⟨by positivity, inv_lt_one_of_one_lt₀ hp⟩ hyroot
    have hinv := congrArg (fun r : ℝ => r⁻¹) hyρ
    rw [inv_inv, ← hLambda] at hinv
    linarith
  · rw [hLambda]
    exact he.1


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset Filter
open scoped Topology

private theorem choose_two_next (m : ℕ) : (m+1).choose 2 = m + m.choose 2 := by
  calc
    _ = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    _ = _ := by rw [Nat.choose_one_right]

private theorem triangular_interval_unique {m k n : ℕ}
    (hm : m.choose 2 ≤ n ∧ n < (m+1).choose 2)
    (hk : k.choose 2 ≤ n ∧ n < (k+1).choose 2) : m = k := by
  rcases lt_trichotomy m k with h | h | h
  · have he := Nat.choose_le_choose 2 (show m+1 ≤ k by omega)
    omega
  · exact h
  · have he := Nat.choose_le_choose 2 (show k+1 ≤ m by omega)
    omega

def stageSlot (t : ℕ) : Σ m : ℕ, Fin (m+2) :=
  ⟨(blockStage t).1-2, ⟨(blockStage t).2, by
    have hs := stage_spec t
    omega⟩⟩

private theorem stageSlot_modulus (t : ℕ) : (stageSlot t).1+2 = (blockStage t).1 := by
  have hs := (stage_spec t).1
  change (blockStage t).1-2+2 = _
  omega

private theorem stageSlot_lag (t : ℕ) :
    ((stageSlot t).1+2).choose 2 + (stageSlot t).2.val = t+1 := by
  change ((stageSlot t).1+2).choose 2 + (blockStage t).2 = t+1
  rw [stageSlot_modulus]
  exact (stage_spec t).2.2

noncomputable def stageEquiv : ℕ ≃ Σ m : ℕ, Fin (m+2) :=
  Equiv.ofBijective stageSlot (by
    constructor
    · intro s t he
      have hl := stageSlot_lag s
      rw [he, stageSlot_lag] at hl
      omega
    · rintro ⟨m, r⟩
      let lag := (m+2).choose 2 + r.val
      have hp : 0 < lag := by
        have hbase := Nat.choose_le_choose 2 (show 2 ≤ m+2 by omega)
        change 1 ≤ (m+2).choose 2 at hbase
        unfold lag
        omega
      let t := lag-1
      have ht : t+1 = lag := by dsimp [t]; omega
      have hb : (m+2).choose 2 ≤ t+1 ∧ t+1 < (m+2+1).choose 2 := by
        rw [ht, choose_two_next (m+2)]
        have hr := r.isLt
        unfold lag
        omega
      have hm := triangular_interval_unique (stage_triangular_bounds t) hb
      have hs : (stageSlot t).1 = m := by
        have he := stageSlot_modulus t
        omega
      have hval : (stageSlot t).2.val = r.val := by
        change (blockStage t).2 = _
        have he := (stage_spec t).2.2
        rw [hm, ht] at he
        unfold lag at he
        omega
      refine ⟨t, Sigma.ext hs ?_⟩
      exact (Fin.heq_ext_iff (congrArg (·+2) hs)).mpr hval)

theorem sourceSeries_eq_grouped {x : ℝ} (hx : 0 < x) :
    sourceSeries x = groupedSourceSeries x := by
  let z := (1+x)⁻¹
  have hbase : 1 < 1+x := by linarith
  have hz₀ : 0 < z := by dsimp [z]; positivity
  have hz₁ : z < 1 := inv_lt_one_of_one_lt₀ hbase
  let f : (Σ m : ℕ, Fin (m+2)) → ℝ :=
    fun p => (1 / ((p.1+2 : ℕ) : ℝ)) * z ^ ((p.1+2).choose 2 + p.2.val)
  have point (t : ℕ) : f (stageEquiv t) = weight t * z^(t+1) := by
    change f (stageSlot t) = _
    dsimp only [f]
    rw [stageSlot_lag, stageSlot_modulus, weight, inv_eq_one_div]
  have hs : Summable f := by
    apply stageEquiv.summable_iff.mp
    have hw := (characteristic_summable hz₀.le hz₁).mul_left z⁻¹
    apply hw.congr
    intro t
    change z⁻¹ * (weight t * z^(t+2)) = f (stageEquiv t)
    rw [point, pow_succ z (t+1)]
    field_simp [hz₀.ne']
  calc
    sourceSeries x = ∑' t, f (stageEquiv t) := by
      unfold sourceSeries
      exact tsum_congr (fun t => (point t).symm)
    _ = ∑' p, f p := stageEquiv.tsum_eq f
    _ = groupedSourceSeries x := by
      rw [hs.tsum_sigma, groupedSourceSeries]
      apply tsum_congr
      intro m
      simp only [f, tsum_fintype, ← mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => z^((m+2).choose 2+k)) (m+2),
        sum_Ico_eq_sum_range, show m+3 = m+2+1 by omega, choose_two_next (m+2), Nat.add_sub_cancel]

/-- Both conjectured limits for A398367, with the characteristic equation
in the grouped form of the original source. -/
theorem a398367_grouped_limits :
    ∃ x : ℝ, 0 < x ∧ x = groupedSourceSeries x ∧
      (∀ y > 0, y = groupedSourceSeries y → y = x) ∧
      Tendsto (fun k => (onesRunLength (k+1) : ℝ) / onesRunLength k) atTop (𝓝 (1+x)) ∧
      Tendsto followingMean atTop (𝓝 (1/x^2)) := by
  obtain ⟨x, hx, he, hu, hL, hT⟩ := a398367_phase_limits
  refine ⟨x, hx, he.trans (sourceSeries_eq_grouped hx), ?_, hL, hT⟩
  intro y hy he'
  exact hu y hy (he'.trans (sourceSeries_eq_grouped hy).symm)


end OMA.S_oeis_a398367

namespace OMA.S_oeis_a398367

open Finset Filter
open scoped Topology

/-- Zero-based starting index of a maximal run of ones. -/
def onesStart : ℕ → ℕ
  | 0 => 0
  | k+1 => phaseTime (k+1)

/-- Zero-based starting index of its following run of greater writes. -/
def greaterStart (k : ℕ) : ℕ := phaseTime k + freshLength k

theorem ones_phase_length (k : ℕ) : greaterStart k - onesStart k = onesRunLength k := by
  cases k with
  | zero => rfl
  | succ k => simp [greaterStart, onesStart, onesRunLength]

theorem greater_phase_length (k : ℕ) : onesStart (k+1) - greaterStart k = olderLength k := by
  rw [onesStart, phaseTime_succ, greaterStart, total_length (all_frontiers k)]
  omega

theorem consecutive_phase_indices (k : ℕ) :
    onesStart k < greaterStart k ∧ greaterStart k < onesStart (k+1) := by
  have hL : 0 < onesRunLength k := by
    cases k with
    | zero => simp [onesRunLength]
    | succ k => exact Nat.sub_pos_of_lt (all_frontiers (k+1)).1
  have hT := olderLength_positive k
  have heL := ones_phase_length k
  have heT := greater_phase_length k
  omega

theorem ones_at_literal_run {k n : ℕ} (hlo : onesStart k ≤ n) (hhi : n < onesStart (k+1)) :
    writtenAt n = 1 ↔ n < greaterStart k := by
  by_cases hn : phaseTime k ≤ n
  · have hidx : phaseTime k + (n-phaseTime k) = n := by omega
    have hcap : n-phaseTime k < passLength (phaseState k) := by
      rw [onesStart, phaseTime_succ] at hhi
      omega
    have he := (phase_write_one_iff hcap)
    rw [hidx] at he
    unfold greaterStart
    exact he.trans (by omega)
  · cases k with
    | zero =>
      change ¬1 ≤ n at hn
      have hzero : n = 0 := by omega
      subst n
      decide
    | succ k => exact False.elim (hn hlo)

theorem greater_at_literal_run {k n : ℕ} (hlo : greaterStart k ≤ n) (hhi : n < onesStart (k+1)) :
    1 < writtenAt n := by
  have hind := consecutive_phase_indices k
  have he := ones_at_literal_run (hind.1.le.trans hlo) hhi
  have hn := written_positive (trace n).1
  change 0 < writtenAt n at hn
  have hne : writtenAt n ≠ 1 := fun hc => (Nat.not_lt_of_ge hlo) (he.mp hc)
  omega

theorem literal_greater_mean (k : ℕ) :
    followingMean k =
      (∑ n ∈ Ico (greaterStart k) (onesStart (k+1)), (writtenAt n : ℝ)) /
        (onesStart (k+1) - greaterStart k : ℕ) := by
  unfold followingMean olderDistance
  rw [sum_Ico_eq_sum_range, greater_phase_length, Nat.cast_sum]
  rfl

theorem literal_ones_ratio (k : ℕ) :
    (onesRunLength (k+1) : ℝ) / onesRunLength k =
      ((greaterStart (k+1) - onesStart (k+1) : ℕ) : ℝ) /
        (greaterStart k - onesStart k : ℕ) := by
  rw [ones_phase_length, ones_phase_length]

/-- A full literal formulation. The arrays of run starts partition the stream
into alternating nonempty runs and the limits use the actual run lengths
and the actual sums of written values. -/
theorem a398367_literal_runs :
    ∃ start large : ℕ → ℕ, start 0 = 0 ∧
      (∀ k, start k < large k ∧ large k < start (k+1)) ∧
      (∀ k n, start k ≤ n → n < large k → writtenAt n = 1) ∧
      (∀ k n, large k ≤ n → n < start (k+1) → 1 < writtenAt n) ∧
      ∃ x : ℝ, 0 < x ∧ x = groupedSourceSeries x ∧
        (∀ y > 0, y = groupedSourceSeries y → y = x) ∧
        Tendsto (fun k => (((large (k+1) - start (k+1) : ℕ) : ℝ) /
          (large k - start k : ℕ))) atTop (𝓝 (1+x)) ∧
        Tendsto (fun k => (∑ n ∈ Ico (large k) (start (k+1)), (writtenAt n : ℝ)) /
          (start (k+1) - large k : ℕ)) atTop (𝓝 (1/x^2)) := by
  refine ⟨onesStart, greaterStart, rfl, consecutive_phase_indices, ?_,
    fun k n => greater_at_literal_run (k := k) (n := n), ?_⟩
  · intro k n hlo hhi
    exact (ones_at_literal_run hlo (hhi.trans (consecutive_phase_indices k).2)).mpr hhi
  · obtain ⟨x, hx, he, hu, hL, hT⟩ := a398367_grouped_limits
    refine ⟨x, hx, he, hu, hL.congr (fun k => literal_ones_ratio k), hT.congr (fun k => literal_greater_mean k)⟩


end OMA.S_oeis_a398367

theorem OMA.solution : OMA.S_oeis_a398367.RegistryClaim :=
  OMA.S_oeis_a398367.a398367_literal_runs
