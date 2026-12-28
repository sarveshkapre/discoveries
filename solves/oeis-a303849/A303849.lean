import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Parity

/-!
# Decimal masks (OEIS A303849 and A303847)

The greedy stream only needs the least positive accepted prefix, provided
that prefix is a single digit. At one digit scale there is a reserve of
long terms and a possibly punctured interval of short terms.
-/

namespace DecimalMasks

open Finset

/-- Right alignment deletes exactly as many digits as the shorter number has. -/
def scale (x : ℕ) : ℕ := 10 ^ Nat.log 10 x

def Shows (P : ℕ → Prop) (x y : ℕ) : Prop :=
  10 * scale x ≤ y ∧ P (y / (10 * scale x))

def Fits (P : ℕ → Prop) (x y : ℕ) : Prop := Shows P x y ∨ Shows P y x

structure Digit (P : ℕ → Prop) (d : ℕ) : Prop where
  pos : 0 < d
  small : d < 10
  accepted : P d
  least : ∀ x, 0 < x → P x → d ≤ x

structure State where
  last : ℕ
  used : Finset ℕ

def State.take (s : State) (y : ℕ) : State := ⟨y, insert y s.used⟩

def Free (s : State) (x : ℕ) : Prop := 0 < x ∧ x ∉ s.used

def Legal (P : ℕ → Prop) (s : State) (x : ℕ) : Prop :=
  Free s x ∧ Fits P s.last x

def start : State := ⟨1, {1}⟩

/-- The large entries form a contiguous block starting at d times the mask modulus.
If the last entry is long, there is still a free short entry at this scale. -/
structure Frame (d : ℕ) (s : State) (b j : ℕ) : Prop where
  power : ∃ e : ℕ, b = 10 ^ e
  full : ∀ x, 0 < x → x < b → x ∈ s.used
  block : ∀ x, 10 * b ≤ x → (x ∈ s.used ↔ d * (10 * b) ≤ x ∧ x < d * (10 * b) + j)
  balance : 2 * j ≤ s.used.card
  turn :
    (b ≤ s.last ∧ s.last < 10 * b ∧ 2 * j < s.used.card) ∨
    (d * (10 * b) ≤ s.last ∧ s.last < d * (10 * b) + j ∧ ∃ x < 10 * b, Free s x)

variable {s : State} {d b j x y : ℕ} {P : ℕ → Prop}

lemma initial : Frame d start 1 0 := by
  refine ⟨⟨0, by simp⟩, ?_, ?_, by simp, Or.inl (by simp [start])⟩
  · intro x hx hx'
    omega
  · intro x hx
    simp [start]
    omega

lemma Frame.pos (f : Frame d s b j) : 0 < b := by
  obtain ⟨e, rfl⟩ := f.power
  exact Nat.pow_pos (by decide)

lemma Frame.width (f : Frame d s b j) (lo : b ≤ x) (hi : x < 10 * b) :
    scale x = b := by
  obtain ⟨e, rfl⟩ := f.power
  rw [scale, Nat.log_eq_of_pow_le_of_lt_pow lo (by simpa [pow_succ, Nat.mul_comm] using hi)]

lemma Digit.bounds (h : Digit P d) (b : ℕ) :
    10 * b ≤ d * (10 * b) ∧ d * (10 * b) + 10 * b ≤ 10 * (10 * b) := by
  constructor
  · simpa using Nat.mul_le_mul_right (10 * b) h.pos
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h.small

lemma Frame.size (f : Frame d s b j) : s.used.card ≤ 10 * b + j := by
  have sub : s.used ⊆ range (10 * b) ∪ Ico (d * (10 * b)) (d * (10 * b) + j) := by
    intro x hx
    by_cases h : x < 10 * b
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_Ico.mpr ((f.block _ (by omega)).mp hx))
  have h := (card_le_card sub).trans (card_union_le _ _)
  simpa [Nat.card_Ico] using h

lemma Frame.free_lower (f : Frame d s b j) (hx : Free s x) : b ≤ x :=
  Nat.le_of_not_lt fun h => hx.2 (f.full x hx.1 h)

lemma Frame.edge (f : Frame d s b j) (h : Digit P d)
    (lx : b ≤ x) (ux : x < 10 * b)
    (ly : d * (10 * b) ≤ y) (uy : y < d * (10 * b) + 10 * b) :
    Shows P x y := by
  rw [Shows, f.width lx ux, Nat.div_eq_of_lt_le ly (by rw [Nat.succ_mul]; exact uy)]
  exact ⟨(h.bounds b).1.trans ly, h.accepted⟩


/-- A choice that works for every predicate with the same first digit. -/
def Choice (d : ℕ) (s : State) (y : ℕ) : Prop :=
  ∀ Q, Digit Q d → Legal Q s y ∧ ∀ z, Legal Q s z → y ≤ z

def Good (d : ℕ) (s : State) : Prop := ∃ b j, Frame d s b j

lemma Frame.short (f : Frame d s b j) (h : Digit P d)
    (lo : b ≤ s.last) (hi : s.last < 10 * b) (room : 2 * j < s.used.card) :
    ∃ y, Choice d s y ∧ Good d (s.take y) := by
  have spare : j < 10 * b := by have := f.size; omega
  obtain ⟨low, high⟩ := h.bounds b
  let y := d * (10 * b) + j
  have ly : 10 * b ≤ y := by unfold y; omega
  have fy : Free s y := by
    refine ⟨by have := f.pos; omega, ?_⟩
    rw [f.block y ly]
    exact fun t => (Nat.lt_irrefl y) t.2
  refine ⟨y, ?_, ?_⟩
  · intro Q hQ
    refine ⟨⟨fy, Or.inl (f.edge hQ lo hi (by unfold y; omega) (by unfold y; omega))⟩, ?_⟩
    rintro z ⟨fz, hlink | hlink⟩
    · rw [Shows, f.width lo hi] at hlink
      have hpos : 0 < 10 * b := by have := f.pos; omega
      have hp : 1 ≤ z / (10 * b) :=
        (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlink.1)
      have lz := (Nat.le_div_iff_mul_le hpos).mp (hQ.least _ hp hlink.2)
      exact Nat.le_of_not_lt fun hz => fz.2 ((f.block z hlink.1).mpr ⟨lz, hz⟩)
    · have lz := f.free_lower fz
      have uz : z < 10 * scale z := by
        simpa [scale, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (b := 10) (by decide) z
      have u := hlink.1
      have w := f.width lz (by omega)
      omega
  · have hc : (s.take y).used.card = s.used.card + 1 := card_insert_of_notMem fy.2
    by_cases more : ∃ x < 10 * b, Free s x
    · refine ⟨b, j + 1, f.power, ?_, ?_, by omega, Or.inr ?_⟩
      · intro x px ux
        exact mem_insert_of_mem (f.full _ px ux)
      · intro x hx
        simp only [State.take, mem_insert, f.block x hx, y]
        omega
      · obtain ⟨x, ux, px, nx⟩ := more
        refine ⟨by change d * (10 * b) ≤ y; unfold y; omega,
          by change y < _; unfold y; omega, x, ux, px, ?_⟩
        simpa [State.take, show x ≠ y by omega] using nx
    · refine ⟨10 * b, 0, ?_, ?_, ?_, by simp, Or.inl ?_⟩
      · obtain ⟨e, he⟩ := f.power
        exact ⟨e + 1, by rw [he, pow_succ, Nat.mul_comm]⟩
      · intro x px ux
        apply mem_insert_of_mem
        exact Classical.byContradiction fun hx => more ⟨x, ux, px, hx⟩
      · intro x hx
        have hxb : 10 * b ≤ x := by omega
        simp only [State.take, mem_insert, f.block x hxb, y]
        omega
      · exact ⟨ly, by change y < 10 * (10 * b); unfold y; omega, by rw [hc]; omega⟩

lemma Frame.long (f : Frame d s b j)
    (lo : d * (10 * b) ≤ s.last) (hi : s.last < d * (10 * b) + j)
    (more : ∃ x < 10 * b, Free s x) :
    ∃ y, Choice d s y ∧ Good d (s.take y) := by
  classical
  have ex : ∃ x, Free s x := by obtain ⟨x, _, hx⟩ := more; exact ⟨x, hx⟩
  let y := Nat.find ex
  have fy : Free s y := Nat.find_spec ex
  have ly := f.free_lower fy
  have uy : y < 10 * b := by
    obtain ⟨x, hx, fx⟩ := more
    exact (Nat.find_min' ex fx).trans_lt hx
  have bal := f.balance
  have size := f.size
  have hc : (s.take y).used.card = s.used.card + 1 := card_insert_of_notMem fy.2
  refine ⟨y, ?_, b, j, f.power, ?_, ?_, by omega, Or.inl ⟨ly, uy, by omega⟩⟩
  · intro Q hQ
    exact ⟨⟨fy, Or.inr (f.edge hQ ly uy lo (by omega))⟩, fun _ hz => Nat.find_min' ex hz.1⟩
  · intro x px hx
    exact mem_insert_of_mem (f.full _ px hx)
  · intro x hx
    simpa [State.take, show x ≠ y by omega] using f.block x hx

theorem advance (h : Digit P d) (g : Good d s) :
    ∃ y, Choice d s y ∧ Good d (s.take y) := by
  obtain ⟨b, j, f⟩ := g
  rcases f.turn with ⟨l, u, t⟩ | ⟨l, u, t⟩
  · exact f.short h l u t
  · exact f.long l u t



open scoped Classical in
noncomputable def pick (P : ℕ → Prop) (s : State) : ℕ :=
  if ex : ∃ y, Legal P s y then Nat.find ex else 0

lemma Choice.pick_eq (c : Choice d s y) (h : Digit P d) : pick P s = y := by
  classical
  obtain ⟨hy, least⟩ := c P h
  have ex : ∃ z, Legal P s z := ⟨y, hy⟩
  rw [pick, dif_pos ex]
  exact le_antisymm (Nat.find_min' ex hy) (least _ (Nat.find_spec ex))

noncomputable def run (P : ℕ → Prop) : ℕ → State
  | 0 => start
  | n + 1 => (run P n).take (pick P (run P n))

noncomputable def term (P : ℕ → Prop) (n : ℕ) := (run P n).last

lemma invariant (h : Digit P d) (n : ℕ) : Good d (run P n) := by
  induction n with
  | zero => exact ⟨1, 0, initial⟩
  | succ n ih =>
    obtain ⟨y, cy, gy⟩ := advance h ih
    rw [run, cy.pick_eq h]
    exact gy

theorem step (h : Digit P d) (n : ℕ) : Choice d (run P n) (term P (n + 1)) := by
  obtain ⟨y, cy, _⟩ := advance h (invariant h n)
  change Choice d _ (pick P (run P n))
  rwa [cy.pick_eq h]

lemma history (n x : ℕ) :
    x ∈ (run P n).used ↔ ∃ k ≤ n, term P k = x := by
  induction n with
  | zero => simp [term, run, start, eq_comm]
  | succ n ih =>
    change x ∈ insert (term P (n + 1)) (run P n).used ↔ _
    rw [mem_insert, ih]
    constructor
    · rintro (e | ⟨k, hk, e⟩)
      · exact ⟨n + 1, le_rfl, e.symm⟩
      · exact ⟨k, by omega, e⟩
    · rintro ⟨k, hk, e⟩
      rcases (Nat.eq_or_lt_of_le hk) with rfl | lt
      · exact Or.inl e.symm
      · exact Or.inr ⟨k, by omega, e⟩

lemma size_run (h : Digit P d) (n : ℕ) : (run P n).used.card = n + 1 := by
  induction n with
  | zero => simp [run, start]
  | succ n ih =>
    change (insert (term P (n + 1)) (run P n).used).card = _
    rw [card_insert_of_notMem ((step h n P h).1.1.2), ih]

/-- Every value occurs, with the zero-based index at most 20 times its value. -/
theorem covers (h : Digit P d) (px : 0 < x) : ∃ k ≤ 20 * x, term P k = x := by
  obtain ⟨b, j, f⟩ := invariant h (20 * x)
  have size := f.size
  have bal := f.balance
  rw [size_run h] at size bal
  exact (history _ _).mp (f.full _ px (by omega))

theorem same {Q : ℕ → Prop} (h : Digit P d) (k : Digit Q d) : term P = term Q := by
  have states (n : ℕ) : run P n = run Q n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨y, cy, _⟩ := advance h (invariant h n)
      rw [run, run, ← ih, cy.pick_eq h, cy.pick_eq k]
  exact funext fun n => congrArg State.last (states n)



def Admissible (P : ℕ → Prop) (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ n, Fits P (a n) (a (n + 1))

theorem admissible (h : Digit P d) : Admissible P (term P) := by
  have distinct (i j : ℕ) (lt : i < j) : term P i ≠ term P j := by
    obtain _ | j := j
    · omega
    · exact fun e => (step h j P h).1.1.2 ((history j _).mpr ⟨i, by omega, e⟩)
  refine ⟨?_, ?_, fun n => (step h n P h).1.2⟩
  · rintro (_ | n)
    · exact Nat.zero_lt_one
    · exact (step h n P h).1.1.1
  · intro i j e
    exact Nat.le_antisymm (Nat.le_of_not_lt fun t => distinct _ _ t e.symm)
      (Nat.le_of_not_lt fun t => distinct _ _ t e)

/-- Greedy choices really extend forever, and minimize at every first difference. -/
theorem earliest (h : Digit P d) {a : ℕ → ℕ} (ha : Admissible P a)
    (n : ℕ) (before : ∀ k < n, term P k = a k) : term P n ≤ a n := by
  obtain _ | n := n
  · exact ha.1 0
  · refine (step h n P h).2 _ ⟨⟨ha.1 _, ?_⟩, ?_⟩
    · intro seen
      obtain ⟨k, l, e⟩ := (history _ _).mp seen
      have eq := ha.2.1 ((before k (by omega)).symm.trans e)
      omega
    · change Fits P (term P n) _
      rw [before n (by omega)]
      exact ha.2.2 n

/-- On every adjacent pair the entire exposed decimal prefix is d. -/
theorem exposed (h : Digit P d) (n : ℕ) :
    Fits (fun x => x = d) (term P n) (term P (n + 1)) := by
  have eq : Digit (fun x => x = d) d :=
    ⟨h.pos, h.small, rfl, fun _ _ e => Nat.le_of_eq e.symm⟩
  exact (step h n _ eq).1.2

lemma prime_digit : Digit Nat.Prime 2 :=
  ⟨by decide, by decide, Nat.prime_two, fun _ _ hp => hp.two_le⟩

lemma even_digit : Digit Even 2 := by
  refine ⟨by decide, by decide, ⟨1, rfl⟩, ?_⟩
  rintro x px ⟨k, hk⟩
  omega

/-- Mathar's proposed identification, reindexed so that the first term has index zero. -/
theorem mathar : term Even = term Nat.Prime := same even_digit prime_digit

theorem solutions :
    Admissible Even (term Even) ∧ Admissible Nat.Prime (term Nat.Prime) ∧
    (∀ x : ℕ, 0 < x → ∃ k ≤ 20 * x, term Even k = x) ∧
    (∀ n, Fits (fun x => x = 2) (term Even n) (term Even (n + 1))) :=
  ⟨admissible even_digit, admissible prime_digit, fun _ => covers even_digit, exposed even_digit⟩


end DecimalMasks
