import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Why the E positions in OEIS A319537 never run out

Use one queue of unused positions from a finite starting point. More positions
than E-free names suffice for one stage. Most names give at least two
positions, so there are also enough for the next stage.
-/

namespace LetterQueue

open Finset

abbrev Word := List Char

private def units (n : ℕ) : Word :=
  (["", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine",
    "ten", "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen",
    "seventeen", "eighteen", "nineteen"].getD n "").toList

private def tens (n : ℕ) : Word :=
  (["", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy",
    "eighty", "ninety"].getD n "").toList

/-- Read a group of three digits, omitting an all-zero group. -/
def block (n : ℕ) : Word :=
  (if n < 100 then [] else units (n / 100) ++ "hundred".toList) ++
    (if n % 100 < 20 then units (n % 100) else tens (n % 100 / 10) ++ units (n % 10))

/-- Count just the E's in the groups, ignoring the intervening scale words. -/
def baseCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => baseCount k (n / 1000) + (block (n % 1000)).count 'e'

/-- Numbers in k groups with at most b occurrences before adding scale words. -/
def few (k b : ℕ) := (range (1000 ^ k)).filter (fun n => baseCount k n ≤ b)

private lemma one_group :
    (few 1 0).card ≤ 20 ∧ (few 1 1).card ≤ 120 := by
  decide +kernel

private def join (s t : Finset ℕ) :=
  (s ×ˢ t).image fun x => x.1 * 1000 + x.2

private lemma join_bound (s t : Finset ℕ) : (join s t).card ≤ s.card * t.card :=
  card_image_le.trans_eq (card_product s t)

private lemma join_mem {s t : Finset ℕ} {n : ℕ} (h : n / 1000 ∈ s) (h' : n % 1000 ∈ t) :
    n ∈ join s t :=
  mem_image.mpr ⟨(n / 1000, n % 1000), mem_product.mpr ⟨h, h'⟩, Nat.div_add_mod' n 1000⟩

private lemma split {n k b : ℕ} (h : n ∈ few (k + 1) b) :
    n / 1000 < 1000 ^ k ∧ n % 1000 < 1000 ^ 1 ∧
    baseCount k (n / 1000) + baseCount 1 (n % 1000) ≤ b := by
  simp only [few, mem_filter, mem_range, pow_succ, baseCount] at h
  refine ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr h.1, Nat.mod_lt _ (by decide), ?_⟩
  simpa [baseCount] using h.2

private lemma zero_step (k : ℕ) : (few (k + 1) 0).card ≤ (few k 0).card * 20 := by
  refine le_trans (card_le_card ?_) ((join_bound (few k 0) (few 1 0)).trans
    (Nat.mul_le_mul_left _ one_group.1))
  intro n hn
  obtain ⟨ha, hb, hc⟩ := split hn
  exact join_mem (mem_filter.mpr ⟨mem_range.mpr ha, by omega⟩)
    (mem_filter.mpr ⟨mem_range.mpr hb, by omega⟩)

private lemma one_step (k : ℕ) :
    (few (k + 1) 1).card ≤ (few k 1).card * 20 + (few k 0).card * 120 := by
  have h : few (k + 1) 1 ⊆ join (few k 1) (few 1 0) ∪ join (few k 0) (few 1 1) := by
    intro n hn
    obtain ⟨ha, hb, hc⟩ := split hn
    rw [mem_union]
    by_cases e : baseCount 1 (n % 1000) = 0
    · exact Or.inl (join_mem (mem_filter.mpr ⟨mem_range.mpr ha, by omega⟩)
        (mem_filter.mpr ⟨mem_range.mpr hb, by omega⟩))
    · exact Or.inr (join_mem (mem_filter.mpr ⟨mem_range.mpr ha, by omega⟩)
        (mem_filter.mpr ⟨mem_range.mpr hb, by omega⟩))
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((join_bound _ _).trans (Nat.mul_le_mul_left _ one_group.1))
    ((join_bound _ _).trans (Nat.mul_le_mul_left _ one_group.2))))

theorem rare (k : ℕ) : (few (k + 2) 0).card ≤ 400 * 20 ^ k ∧
    (few (k + 2) 1).card ≤ 4800 * 40 ^ k := by
  induction k with
  | zero =>
    obtain ⟨h, h'⟩ := one_group
    have hz := zero_step 1
    have hs := one_step 1
    norm_num at *
    omega
  | succ k ih =>
    have h := zero_step (k + 2)
    have h' := one_step (k + 2)
    have hpow : 20 ^ k ≤ 40 ^ k := Nat.pow_le_pow_left (by decide) _
    rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ, pow_succ 40]
    omega

/-- The word length bound is per name, including all scale words.
The E count can only increase when those scale words are included. -/
structure Spelling (w : ℕ → Word) : Prop where
  short (k n : ℕ) : n < 1000 ^ (k + 2) → (w n).length ≤ 60 * 20 ^ k
  letters (k n : ℕ) : n < 1000 ^ (k + 2) → baseCount (k + 2) n ≤ (w n).count 'e'

/-- Positions are one-based. The starting offset is the length already printed. -/
def tickets : ℕ → Word → List ℕ
  | _, [] => []
  | m, a :: l =>
    if a == 'e' then (m + 1) :: tickets (m + 1) l else tickets (m + 1) l

private lemma ticket_count (m : ℕ) (l : Word) :
    (tickets m l).length = l.count 'e' := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih =>
    rw [tickets, List.count_cons]
    split <;> simp_all

private lemma ticket_range (m : ℕ) (l : Word) :
    (tickets m l).Pairwise (· < ·) ∧
      ∀ x ∈ tickets m l, m < x ∧ x ≤ m + l.length := by
  induction l generalizing m with
  | nil => simp [tickets]
  | cons a l ih =>
    obtain ⟨h, h'⟩ := ih (m + 1)
    rw [tickets, List.length_cons]
    split
    · refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (h' x hx).1, h⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := h' x hx
        omega
    · exact ⟨h, fun x hx => by have := h' x hx; omega⟩

structure Tape where
  last : ℕ
  stop : ℕ
  queue : List ℕ

def Tape.Ordered (s : Tape) :=
  (s.last :: s.queue).Pairwise (· < ·) ∧ ∀ x ∈ s.last :: s.queue, x ≤ s.stop

/-- An empty queue stalls. The theorem will rule this branch out. -/
def step (w : ℕ → Word) (s : Tape) : Tape :=
  match s.queue with
  | [] => s
  | x :: q => ⟨x, s.stop + (w x).length, q ++ tickets s.stop (w x)⟩

private lemma advances {s : Tape} (h : s.Ordered) (ne : 0 < s.queue.length)
    (w : ℕ → Word) :
    (step w s).Ordered ∧ s.last < (step w s).last ∧ (step w s).last ≤ s.stop ∧
    (step w s).stop = s.stop + (w (step w s).last).length ∧
    (step w s).queue.length + 1 = s.queue.length + (w (step w s).last).count 'e' := by
  obtain ⟨v, m, _ | ⟨x, q⟩⟩ := s
  · simp at ne
  obtain ⟨hp, hb⟩ := h
  obtain ⟨hv, hq⟩ := List.pairwise_cons.mp hp
  obtain ⟨hr, hr'⟩ := ticket_range m (w x)
  change (Tape.mk x (m + (w x).length) (q ++ tickets m (w x))).Ordered ∧
    v < x ∧ x ≤ m ∧ _ ∧ _
  have hb' : ∀ a ∈ x :: q, a ≤ m := fun a ha => hb a (List.mem_cons_of_mem _ ha)
  refine ⟨?_, hv x (by simp), hb' x (by simp), rfl, ?_⟩
  · change ((x :: q) ++ tickets m (w x)).Pairwise (· < ·) ∧
      ∀ a ∈ (x :: q) ++ tickets m (w x), a ≤ m + (w x).length
    refine ⟨List.pairwise_append.mpr ⟨hq, hr, fun a ha b hb =>
      lt_of_le_of_lt (hb' a ha) (hr' b hb).1⟩, ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with e | e
    · exact (hb' _ e).trans (Nat.le_add_right ..)
    · exact (hr' _ e).2
  · simp only [step, List.length_append, List.length_cons, ticket_count]
    omega

/-- Number of exceptional integers already passed, including ones never used. -/
private def spent (k b x : ℕ) := ((few (k + 2) b).filter (· ≤ x)).card

private lemma spend_le (k b x : ℕ) : spent k b x ≤ (few (k + 2) b).card :=
  card_filter_le _ _

private lemma spend {w : ℕ → Word} (hw : Spelling w) (k b : ℕ) {v x : ℕ}
    (hv : v < x) (hx : x < 1000 ^ (k + 2)) :
    spent k b v ≤ spent k b x ∧
      ((w x).count 'e' ≤ b → spent k b v < spent k b x) := by
  let s := few (k + 2) b
  have h : s.filter (· ≤ v) ⊆ s.filter (· ≤ x) := by
    intro n hn
    obtain ⟨h, h'⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨h, h'.trans hv.le⟩
  refine ⟨card_le_card h, fun he => card_lt_card ⟨h, fun he' => ?_⟩⟩
  have hx' : x ∈ s := mem_filter.mpr ⟨mem_range.mpr hx, (hw.letters k x hx).trans he⟩
  exact hv.not_ge (mem_filter.mp (he' (mem_filter.mpr ⟨hx', le_rfl⟩))).2

private def budget (k : ℕ) (s : Tape) := s.queue.length + spent k 0 s.last

private def score (k : ℕ) (s : Tape) := budget k s + spent k 1 s.last

private def Ready (k : ℕ) (s : Tape) :=
  s.Ordered ∧ (few (k + 2) 0).card < budget k s

private lemma Ready.nonempty {s : Tape} {k : ℕ} (h : Ready k s) : 0 < s.queue.length := by
  have := h.2
  have hs := spend_le k 0 s.last
  unfold budget at *
  omega

private lemma charge {w : ℕ → Word} (hw : Spelling w) {k : ℕ} {s : Tape}
    (h : Ready k s) (hs : s.stop < 1000 ^ (k + 2)) :
    Ready k (step w s) ∧ score k s < score k (step w s) ∧
    (step w s).stop ≤ s.stop + 60 * 20 ^ k := by
  obtain ⟨ho, ht, hb, hl, he⟩ := advances h.1 h.nonempty w
  have hx := hb.trans_lt hs
  have hz := spend hw k 0 ht hx
  have hu := spend hw k 1 ht hx
  have hc := h.2
  refine ⟨⟨ho, ?_⟩, ?_, hl.trans_le (Nat.add_le_add_left (hw.short _ _ hx) _)⟩
  all_goals
    simp only [score, budget] at *
    omega

private def duration (k : ℕ) := 15000 * 40 ^ k

private lemma capacity (k n : ℕ) (hn : n ≤ duration k) :
    10000 * 1000 ^ k + n * (60 * 20 ^ k) < 1000 ^ (k + 2) := by
  have hpow : 800 ^ k ≤ 1000 ^ k := Nat.pow_le_pow_left (by decide) _
  have hpos : 0 < 1000 ^ k := pow_pos (by decide) _
  have h : n * (60 * 20 ^ k) ≤ 900000 * 800 ^ k := calc
    _ ≤ duration k * (60 * 20 ^ k) := Nat.mul_le_mul_right _ hn
    _ = 900000 * 800 ^ k := by
      unfold duration
      rw [show 800 = 40 * 20 by decide, mul_pow]
      ring
  rw [pow_add]
  omega

private def Start (k : ℕ) (s : Tape) :=
  Ready k s ∧ s.stop ≤ 10000 * 1000 ^ k

private lemma phase {w : ℕ → Word} (hw : Spelling w) {k : ℕ} {s : Tape}
    (hs : Start k s) (n : ℕ) (hn : n ≤ duration k) :
    Ready k ((step w)^[n] s) ∧ n ≤ score k ((step w)^[n] s) ∧
      ((step w)^[n] s).stop ≤ 10000 * 1000 ^ k + n * (60 * 20 ^ k) := by
  induction n with
  | zero => exact ⟨hs.1, Nat.zero_le _, by simpa using hs.2⟩
  | succ n ih =>
    have hn' : n ≤ duration k := by omega
    obtain ⟨hr, hc, hb⟩ := ih hn'
    obtain ⟨hr', hc', hb'⟩ := charge hw hr (hb.trans_lt (capacity k n hn'))
    rw [Function.iterate_succ_apply', Nat.succ_mul n, ← add_assoc]
    exact ⟨hr', hc.trans_lt hc', hb'.trans (Nat.add_le_add_right hb _)⟩

private lemma next_phase {w : ℕ → Word} (hw : Spelling w) {k : ℕ} {s : Tape}
    (hs : Start k s) : Start (k + 1) ((step w)^[duration k] s) := by
  obtain ⟨hr, hc, hb⟩ := phase hw hs (duration k) le_rfl
  let t := (step w)^[duration k] s
  refine ⟨⟨hr.1, ?_⟩, ?_⟩
  · have hz := (spend_le k 0 t.last).trans (rare k).1
    have hu := (spend_le k 1 t.last).trans (rare k).2
    have h := (rare (k + 1)).1
    rw [pow_succ] at h
    have hpow : 20 ^ k ≤ 40 ^ k := Nat.pow_le_pow_left (by decide) _
    have hpos : 0 < 20 ^ k := pow_pos (by decide) _
    change duration k ≤ score k t at hc
    change _ < budget (k + 1) t
    unfold duration score budget at *
    omega
  · have h := hb.trans_lt (capacity k (duration k) le_rfl)
    rw [pow_succ 1000 (k + 1)] at h
    omega

private theorem sustainable {w : ℕ → Word} (hw : Spelling w) (n : ℕ) {s : Tape} {k : ℕ}
    (hs : Start k s) : 0 < ((step w)^[n] s).queue.length := by
  induction n using Nat.strong_induction_on generalizing k s with
  | h n ih =>
    by_cases hn : n ≤ duration k
    · exact (phase hw hs n hn).1.nonempty
    have hp : 0 < duration k := Nat.mul_pos (by decide) (pow_pos (by decide) _)
    rw [show n = n - duration k + duration k by omega, Function.iterate_add_apply]
    exact ih _ (by omega) (next_phase hw hs)

/-- The part of the spelling table used up to term 200. -/
def early (n : ℕ) : Word :=
  (if n < 1000 then [] else "onethousand".toList) ++ block (n % 1000)

/-- The first 28 choices, including the last jump to 301. -/
def initial : List ℕ :=
  [5, 11, 80, 4, 7, 9, 22, 24, 29, 32, 41, 300, 51, 58, 75, 79,
    86, 95, 101, 107, 109, 116, 118, 120, 127, 128, 140, 301]

/-- The letters at the end of the first 28 choices. -/
def text := initial.flatMap early

/-- Reset the comparison point to zero. The first comparison of interest
is between the next two terms, not between 301 and 146. -/
def seed : Tape :=
  ⟨0, text.length, (tickets 0 text).filter fun x => !initial.contains x⟩

theorem initial_state :
    initial.Nodup ∧ (∀ x ∈ initial, x ∈ tickets 0 text) ∧
    seed.stop = 311 ∧ seed.queue.length = 36 ∧ seed.queue.head? = some 146 ∧
    seed.Ordered := by
  unfold Tape.Ordered
  decide +kernel

/-- Check only the finite bridge to the first counting estimate. -/
private def test : ℕ → Tape → Bool
  | 0, s => decide (400 < s.queue.length ∧ s.stop ≤ 10000)
  | m + 1, s =>
    match s.queue with
    | [] => false
    | x :: _ => decide (x < 2000) && test m (step early s)

set_option maxRecDepth 4096 in
private lemma bridge : test 172 seed = true := by decide +kernel

private lemma prepared {w : ℕ → Word} (hw : Spelling w)
    (he : ∀ x < 2000, w x = early x) {s : Tape} (ho : s.Ordered)
    (m : ℕ) (ht : test m s = true) (n : ℕ) :
    0 < ((step w)^[n] s).queue.length := by
  induction m generalizing s n with
  | zero =>
    simp only [test, decide_eq_true_eq] at ht
    refine sustainable hw n (k := 0) ⟨⟨ho, ?_⟩, by simpa using ht.2⟩
    have h := (rare 0).1
    unfold budget
    simp only [pow_zero, mul_one] at h
    omega
  | succ m ih =>
    obtain ⟨v, l, _ | ⟨x, q⟩⟩ := s
    · simp [test] at ht
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply]
      have hstep : step w ⟨v, l, x :: q⟩ = step early ⟨v, l, x :: q⟩ := by
        simp [step, he x ht.1]
      exact ih (advances ho (by simp) w).1 (by rw [hstep]; exact ht.2) n

theorem never_empty {w : ℕ → Word} (hw : Spelling w)
    (he : ∀ x < 2000, w x = early x) (n : ℕ) :
    0 < ((step w)^[n] seed).queue.length :=
  prepared hw he initial_state.2.2.2.2.2 172 bridge n

/-- Index zero is a(29). -/
def tail (w : ℕ → Word) (n : ℕ) := ((step w)^[n + 1] seed).last

theorem increasing {w : ℕ → Word} (hw : Spelling w)
    (he : ∀ x < 2000, w x = early x) : StrictMono (tail w) := by
  have ord : ∀ n, ((step w)^[n] seed).Ordered := by
    intro n
    induction n with
    | zero => exact initial_state.2.2.2.2.2
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (advances ih (never_empty hw he n) w).1
  apply strictMono_nat_of_lt_succ
  intro n
  unfold tail
  rw [Function.iterate_succ_apply' _ (n + 1)]
  exact (advances (ord _) (never_empty hw he _) w).2.1

/-- A necessary test for extending a fixed prefix by x. Every selected
position already covered by the text must have the letter E. -/
def compatible (l : List ℕ) (x : ℕ) : Bool :=
  let u := l.flatMap early ++ early x
  !l.contains x && (x :: l).all fun p =>
    decide (u.length < p) || u[p - 1]? == some 'e'

/-- Check that each choice excludes every smaller positive integer.
The entry itself has not been assumed to be lexicographically first. -/
def leastChoices : List ℕ → List ℕ → Bool
  | _, [] => true
  | l, x :: xs =>
    compatible l x &&
    (List.range x).all (fun p => p == 0 || !compatible l p) &&
    leastChoices (l ++ [x]) xs

set_option maxRecDepth 4096 in
theorem prefix_minimal : leastChoices [] initial = true := by decide +kernel

/-- A short-scale extension. Index one is thousand, two million, and so on.
The bound permits up to 1000 letters for the million label and grows twentyfold
at each successive scale. -/
structure Scales where
  label : ℕ → Word
  blank : label 0 = []
  thousand : label 1 = "thousand".toList
  bound (k : ℕ) : (label (k + 2)).length ≤ 1000 * 20 ^ k

variable (g : Scales)

/-- Read from the most significant group down. Suppress a zero group
and its scale label. The parameter i is the scale of the lowest group. -/
def spell (g : Scales) (i n : ℕ) : Word :=
  if _h : n = 0 then []
  else spell g (i + 1) (n / 1000) ++ block (n % 1000) ++
    (if n % 1000 = 0 then [] else g.label i)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private def allowance (g : Scales) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => allowance g k (i + 1) + 24 + (g.label i).length

private lemma allowance_succ (k i : ℕ) :
    allowance g (k + 1) i = allowance g k i + 24 + (g.label (i + k)).length := by
  induction k generalizing i with
  | zero => simp [allowance]
  | succ k ih =>
    rw [allowance, ih, allowance, show i + 1 + k = i + (k + 1) by omega]
    omega

private lemma allowance_bound (k : ℕ) : allowance g (k + 2) 0 ≤ 60 * 20 ^ k := by
  induction k with
  | zero =>
    simp only [allowance, zero_add, g.blank, g.thousand]
    decide
  | succ k ih =>
    rw [show k + 1 + 2 = k + 2 + 1 by omega, allowance_succ, zero_add, pow_succ]
    have := g.bound k
    have hpos : 0 < 20 ^ k := pow_pos (by decide) _
    omega

private lemma no_letters (k : ℕ) : baseCount k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [baseCount, Nat.zero_div, Nat.zero_mod, ih]
    decide

private lemma block_bound (n : ℕ) (hn : n < 1000) : (block n).length ≤ 24 :=
  (show ∀ i : Fin 1000, (block i).length ≤ 24 by decide +kernel) ⟨n, hn⟩

private lemma spell_bounds (k i n : ℕ) (hn : n < 1000 ^ k) :
    (spell g i n).length ≤ allowance g k i ∧ baseCount k n ≤ (spell g i n).count 'e' := by
  induction k generalizing i n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    rw [spell]
    simp [allowance, baseCount]
  | succ k ih =>
    by_cases h : n = 0
    · subst n
      rw [spell, no_letters]
      simp
    have hdiv : n / 1000 < 1000 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by simpa [pow_succ] using hn)
    obtain ⟨hl, he⟩ := ih (i + 1) (n / 1000) hdiv
    have hb := block_bound (n % 1000) (Nat.mod_lt _ (by decide))
    rw [spell, dif_neg h, allowance, baseCount]
    split <;> simp only [List.length_append, List.count_append, List.length_nil] <;> omega

theorem spelling : Spelling (spell g 0) where
  short k n h := (spell_bounds g (k + 2) 0 n h).1.trans (allowance_bound g k)
  letters k n h := (spell_bounds g (k + 2) 0 n h).2

private lemma small_name (x : ℕ) (hx : x < 2000) : spell g 0 x = early x := by
  by_cases h : x = 0
  · subst x
    rw [spell, dif_pos rfl]
    decide
  rw [spell, dif_neg h, g.blank, ite_self, List.append_nil, early]
  by_cases h' : x < 1000
  · rw [if_pos h', show x / 1000 = 0 by omega, spell, dif_pos rfl]
  · rw [if_neg h', show x / 1000 = 1 by omega, spell, dif_neg (by decide),
      show 1 / 1000 = 0 by decide, spell, dif_pos rfl, if_neg (by decide), g.thousand]
    rfl

/-- The tail starting at term 29 is strictly increasing for every such
extension of the English scale names. -/
theorem angelini_sigrist : StrictMono (tail (spell g 0)) :=
  increasing (spelling g) (small_name g)

end LetterQueue
