import Mathlib.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate

/-!
# The parity walk of A294523

A positive integer is represented by the bits after its leading one.
Construct the map level by level. Any move within a level is forced
to rotate the word. A shortest point of an orbit can only alternate.
-/

namespace ParityWalk

open scoped Classical

abbrev Word := List Bool
abbrev Walk := Word → Word

variable {u v w : Word} {b : Bool} {f g : Walk} {n k : ℕ}

def value (w : Word) := w.foldl (fun n b => 2 * n + b.toNat) 1

def bit (w : Word) := w.getLastD true

@[simp] theorem value_nil : value [] = 1 := rfl

@[simp] theorem value_snoc (w : Word) (b : Bool) :
    value (w ++ [b]) = 2 * value w + b.toNat := by
  simp [value, List.foldl_append]

@[simp] theorem bit_snoc (w : Word) (b : Bool) : bit (w ++ [b]) = b :=
  List.getLastD_concat

theorem parity (w : Word) : value w % 2 = (bit w).toNat := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a =>
    rw [value_snoc, bit_snoc]
    cases a <;> simp

theorem bounds (w : Word) : 2 ^ w.length ≤ value w ∧ value w < 2 ^ (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton l a ih =>
    rw [value_snoc, List.length_append, List.length_singleton, Nat.pow_succ _ (l.length + 1)]
    have : a.toNat ≤ 1 := by cases a <;> decide
    rw [Nat.pow_succ] at ih ⊢
    omega

theorem shorter (h : u.length < v.length) : value u < value v :=
  Nat.lt_of_lt_of_le (bounds u).2
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h) (bounds v).1)

theorem represent (hn : 0 < n) : ∃ w, value w = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 1
    · exact ⟨[], e.symm⟩
    obtain ⟨l, hl⟩ := ih (n / 2) (by omega) (by omega)
    by_cases r : n % 2 = 0
    · exact ⟨l ++ [false], by rw [value_snoc, hl, Bool.toNat_false]; omega⟩
    · exact ⟨l ++ [true], by rw [value_snoc, hl, Bool.toNat_true]; omega⟩

theorem unique : Function.Injective value := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro r h
    by_cases e : r = []
    · exact e.symm
    have := shorter (u := []) (v := r) (by cases r; contradiction; simp)
    omega
  | append_singleton l a ih =>
    intro r h
    induction r using List.reverseRecOn with
    | nil =>
      have := shorter (u := []) (v := l ++ [a]) (by simp)
      omega
    | append_singleton r b =>
      rw [value_snoc, value_snoc] at h
      have ha : a.toNat ≤ 1 := by cases a <;> decide
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      have e : a = b := by cases a <;> cases b <;> simp_all <;> omega
      rw [e, ih (show value l = value r by omega)]

/-- Start by reading the current parity, then move and repeat. -/
def trace (f : Walk) (v : Word) : ℕ → Word
  | 0 => []
  | n + 1 => bit v :: trace f (f v) n

def Valid (f : Walk) := ∀ w, trace f (f w) w.length = w

/-- At the first possible disagreement, the value of f is no larger. -/
def First (f : Walk) := Valid f ∧ ∀ g, Valid g → ∀ w,
    (∀ u, value u < value w → f u = g u) → value (f w) ≤ value (g w)

private lemma take_trace (f : Walk) (v : Word) (h : n ≤ k) :
    (trace f v k).take n = trace f v n := by
  induction n generalizing k v with
  | zero => simp [trace]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [trace, trace, List.take_succ_cons, ih _ (by omega)]

private lemma read_prefix (h : Valid f) (v : Word) (hn : n ≤ v.length) :
    trace f (f v) n = v.take n := by
  rw [← take_trace f (f v) hn, h v]

/-- When the destination is no longer than the requested trace, its bits
are forced by its length, including its final bit. -/
private lemma recover (h : Valid f) (ht : trace f (v ++ [b]) (n + 1) = w)
    (hl : v.length ≤ n) :
    v ++ [b] = w.tail.take v.length ++ [w.headD true] := by
  rw [← ht, trace, bit_snoc, List.tail_cons, List.headD_cons, take_trace _ _ hl,
    read_prefix h _ (by simp), List.take_left]

private lemma forced (h : Valid f) (g' : Valid g) (hu : trace f u n = w)
    (hv : trace g v n = w) (hl : u.length = v.length) (hn : u.length ≤ n) : u = v := by
  induction u using List.reverseRecOn with
  | nil => cases v <;> simp_all
  | append_singleton u a =>
    induction v using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton v b =>
      simp only [List.length_append, List.length_singleton] at hl hn
      cases n with
      | zero => omega
      | succ n =>
        rw [recover h hu (by omega), recover g' hv (by omega),
          show u.length = v.length by omega]

private def spin : Word → Word
  | [] => []
  | b :: w => w ++ [b]

private lemma spin_length (w : Word) : (spin w).length = w.length := by
  cases w <;> simp [spin]

private lemma rotation (h : Valid f) (v : Word) (he : (f v).length = v.length) :
    f v = spin v := by
  cases v with
  | nil => simpa [spin] using he
  | cons b v =>
    have t := h (b :: v)
    rw [List.length_cons, trace] at t
    obtain ⟨hb, e⟩ := List.cons.inj t
    induction hh : f (b :: v) using List.reverseRecOn with
    | nil => simp [hh] at he
    | append_singleton l c =>
      rw [hh, bit_snoc] at hb
      simp [hh] at he
      rw [hh, read_prefix h _ (by simp; omega), show v.length = l.length by omega,
        List.take_left] at e
      simp [spin, hb, e]

/-! ## Constructing the first valid walk by word length -/

private def Candidate (f : Walk) (w v : Word) :=
  v = spin w ∨ v.length < w.length ∧ trace f v w.length = w

private lemma shortest (f : Walk) (w : Word) :
    ∃ v, Candidate f w v ∧ ∀ u, Candidate f w u → v.length ≤ u.length := by
  have h : ∃ n, ∃ u, Candidate f w u ∧ u.length = n :=
    ⟨_, _, Or.inl rfl, rfl⟩
  obtain ⟨v, hv, he⟩ := Nat.find_spec h
  exact ⟨v, hv, fun u hu => he ▸ Nat.find_min' h (m := u.length) ⟨u, hu, rfl⟩⟩

private noncomputable def layer : ℕ → Walk
  | 0 => id
  | n + 1 => fun w =>
      if w.length ≤ n then layer n w else (shortest (layer n) w).choose

noncomputable def walk (w : Word) := layer w.length w

private lemma stable (h : w.length ≤ n) : layer n w = walk w := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp only [layer, if_pos hn, ih]

private lemma local_choice (w : Word) :
    Candidate (layer (w.length - 1)) w (walk w) ∧
    ∀ v, Candidate (layer (w.length - 1)) w v → (walk w).length ≤ v.length := by
  cases w with
  | nil => exact ⟨Or.inl rfl, fun _ _ => Nat.zero_le _⟩
  | cons b w =>
    unfold walk
    simp only [List.length_cons, Nat.add_sub_cancel, layer, Nat.not_succ_le_self, if_false]
    exact (shortest (layer w.length) (b :: w)).choose_spec

theorem length_le (w : Word) : (walk w).length ≤ w.length := by
  simpa only [spin_length] using (local_choice w).2 _ (Or.inl rfl)

private lemma transfer (h : ∀ u, u.length < n → walk u = g u)
    (hv : v.length < n) (k : ℕ) : trace walk v k = trace g v k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [trace, trace, ← h v hv, ih (Nat.lt_of_le_of_lt (length_le v) hv)]

private lemma previous (h : v.length < w.length) :
    trace walk v w.length = trace (layer (w.length - 1)) v w.length :=
  transfer (fun _ hu => (stable (by omega)).symm) h _

private lemma step (w : Word) :
    walk w = spin w ∨ trace walk (walk w) w.length = w := by
  rcases (local_choice w).1 with h | ⟨l, e⟩
  · exact Or.inl h
  · exact Or.inr ((previous l).trans e)

private lemma reads (h : n ≤ w.length) : trace walk (walk w) n = w.take n := by
  induction n generalizing w with
  | zero => simp [trace]
  | succ n ih =>
    rcases step w with e | e
    · cases w with
      | nil => simp at h
      | cons b w =>
        simp only [List.length_cons] at h
        rw [e, spin, trace, bit_snoc, ih (by simp; omega),
          List.take_append_of_le_length (by omega), List.take_succ_cons]
    · rw [← take_trace _ _ h, e]

theorem valid : Valid walk := fun w => (reads (w := w) (Nat.le_refl _)).trans List.take_length

lemma minimal (h : trace walk v w.length = w) : (walk w).length ≤ v.length := by
  by_cases e : v.length < w.length
  · exact (local_choice w).2 v (Or.inr ⟨e, (previous e).symm.trans h⟩)
  · exact Nat.le_trans (length_le w) (by omega)

theorem first : First walk := by
  refine ⟨valid, ?_⟩
  intro g hg w before
  have bound : (walk w).length ≤ (g w).length := by
    by_cases e : (g w).length < w.length
    · exact minimal ((transfer (g := g) (fun u l => before u (shorter l)) e _).trans (hg w))
    · exact Nat.le_trans (length_le w) (by omega)
  rcases Nat.eq_or_lt_of_le bound with eq | lt
  · rw [forced valid hg (valid w) (hg w) eq (length_le w)]
  · exact Nat.le_of_lt (shorter lt)

/-! ## The two fixed points and the invariant mixed part -/

def Mixed (w : Word) : Prop := false ∈ w ∧ true ∈ w

lemma mixed_length (h : Mixed w) : 2 ≤ w.length := by
  match w with
  | [] => simp [Mixed] at h
  | [b] => cases b <;> simp [Mixed] at h
  | _ :: _ :: _ => simp

private lemma monochrome (h : ¬Mixed w) :
    (∃ n, w = List.replicate n true) ∨ (∃ n, w = List.replicate (n + 1) false) := by
  by_cases e : false ∈ w
  · right
    have f : true ∉ w := fun t => h ⟨e, t⟩
    have hw : 0 < w.length := by cases w <;> simp_all
    refine ⟨w.length - 1, List.eq_replicate_iff.mpr ⟨by omega, ?_⟩⟩
    intro b hb
    cases b <;> simp_all
  · left
    refine ⟨w.length, List.eq_replicate_iff.mpr ⟨rfl, ?_⟩⟩
    intro b hb
    cases b <;> simp_all

private lemma fixed_trace (he : walk v = v) (n : ℕ) :
    trace walk v n = List.replicate n (bit v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace, he, ih, List.replicate_succ]

theorem one : walk [] = [] := rfl

theorem two : walk [false] = [false] := by
  have h := valid [false]
  have l := length_le [false]
  have ne : walk [false] ≠ [] := by
    intro e
    rw [e] at h
    contradiction
  apply rotation valid [false]
  cases e : walk [false] with
  | nil => contradiction
  | cons a u => rw [e] at l; simp_all

theorem ones (n : ℕ) : walk (List.replicate n true) = [] := by
  have p : trace walk [] (List.replicate n true).length = List.replicate n true := by
    rw [List.length_replicate, fixed_trace one]
    rfl
  exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (minimal p))

theorem zeros (n : ℕ) : walk (List.replicate (n + 1) false) = [false] := by
  let w := List.replicate (n + 1) false
  have p : trace walk [false] w.length = w := by
    unfold w
    rw [List.length_replicate, fixed_trace two]
    rfl
  have l := minimal p
  have ne : walk w ≠ [] := by
    intro e
    have t := valid w
    rw [e, fixed_trace one] at t
    unfold w at t
    rw [List.length_replicate, List.replicate_succ, List.replicate_succ] at t
    exact (by decide : true ≠ false) (List.cons.inj t).1
  have pos : 0 < (walk w).length := by cases e : walk w <;> simp_all
  exact forced valid valid (valid w) p (Nat.le_antisymm l pos)
    (length_le w)

private lemma mixed_start (h : Mixed (trace walk v n)) : Mixed v := by
  by_contra! e
  rcases monochrome e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hb : bit (List.replicate k true) = true := by
      cases k with
      | zero => rfl
      | succ k => rw [List.replicate_succ', bit_snoc]
    cases n with
    | zero => simp [trace, Mixed] at h
    | succ n =>
      rw [trace, hb, ones, fixed_trace one] at h
      simp [Mixed, show bit [] = true by rfl] at h
  · cases n with
    | zero => simp [trace, Mixed] at h
    | succ n =>
      rw [trace, zeros, List.replicate_succ', bit_snoc, fixed_trace two] at h
      simp [Mixed, show bit [false] = false by rfl] at h

theorem mixed_step (h : Mixed w) : Mixed (walk w) :=
  mixed_start (n := w.length) (by rw [valid w]; exact h)

theorem mixed_orbit (h : Mixed w) (k : ℕ) : Mixed (walk^[k] w) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact mixed_step ih

/-! ## A shortest orbit representative must alternate -/

def pair (b : Bool) : Word := [!b, b]

theorem pair_step (b : Bool) : walk (pair b) = pair (!b) := by
  have m : Mixed (pair b) := by cases b <;> simp [Mixed, pair]
  have l : (walk (pair b)).length = (pair b).length :=
    Nat.le_antisymm (length_le _) (mixed_length (mixed_step m))
  rw [rotation valid _ l]
  cases b <;> rfl

private def Flat (w : Word) := ∀ k : ℕ, w.length ≤ (walk^[k] w).length

private lemma flat_step (h : Flat w) : Flat (walk w) := by
  intro k
  exact Nat.le_trans (length_le w) (h (k + 1))

private lemma flips (hm : Mixed w) (h : Flat w) : bit (walk w) = !bit w := by
  have l := mixed_length hm
  have e : (walk w).length = w.length := Nat.le_antisymm (length_le w) (h 1)
  match w with
  | [] => simp at l
  | [_] => simp at l
  | b :: c :: v =>
    rw [rotation valid _ e, spin, bit_snoc]
    have eq : bit (b :: c :: v) = bit (c :: v) := by
      induction v using List.reverseRecOn with
      | nil => rfl
      | append_singleton t a =>
        change bit ((b :: c :: t) ++ [a]) = bit ((c :: t) ++ [a])
        rw [bit_snoc, bit_snoc]
    rw [eq]
    have ne : b ≠ bit (c :: v) := by
      intro he
      have p : trace walk (c :: v) (b :: c :: v).length = b :: c :: v := by
        rw [List.length_cons, trace, valid (c :: v), ← he]
      have hlt := minimal p
      rw [e, List.length_cons] at hlt
      omega
    cases b <;> cases hb : bit (c :: v) <;> simp_all

private lemma alternating (hm : Mixed w) (h : Flat w) (n : ℕ) :
    trace walk w n = trace walk (pair (bit w)) n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have eq (b : Bool) : bit (pair b) = b := rfl
    rw [trace, trace, pair_step, eq, ih (mixed_step hm) (flat_step h), flips hm h]

private lemma flat_bound (hm : Mixed w) (h : Flat w) : w.length ≤ 2 := by
  have p := (alternating (mixed_step hm) (flat_step h) w.length).symm.trans (valid w)
  exact Nat.le_trans (h 1) (minimal p)

theorem reaches_pair (h : Mixed w) :
    ∃ k : ℕ, ∃ b : Bool, walk^[k] w = pair b := by
  have ex : ∃ n, ∃ k : ℕ, (walk^[k] w).length = n := ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec ex
  let v := walk^[k] w
  have hp : Flat v := by
    intro j
    unfold v
    rw [hk, ← Function.iterate_add_apply]
    exact Nat.find_min' ex ⟨j + k, rfl⟩
  have m : Mixed v := mixed_orbit h k
  have e : v.length = 2 := Nat.le_antisymm (flat_bound m hp) (mixed_length m)
  refine ⟨k, ?_⟩
  change ∃ b, v = pair b
  match v with
  | [] => simp at e
  | [_] => simp at e
  | a :: b :: t =>
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at e; omega)
    subst t
    refine ⟨b, ?_⟩
    cases a <;> cases b <;> simp_all [Mixed, pair]

/-! ## Reflection in the binary tree (A054429) -/

def mirror (w : Word) := w.map Bool.not

@[simp] lemma mirror_length (w : Word) : (mirror w).length = w.length := by simp [mirror]

@[simp] lemma mirror_twice (w : Word) : mirror (mirror w) = w := by
  simp [mirror, Function.comp_def]

private lemma mirror_mixed (h : Mixed w) : Mixed (mirror w) := by
  exact ⟨List.mem_map.mpr ⟨true, h.2, rfl⟩, List.mem_map.mpr ⟨false, h.1, rfl⟩⟩

private lemma mirror_bit (h : Mixed w) : bit (mirror w) = !bit w := by
  induction w using List.reverseRecOn with
  | nil => simp [Mixed] at h
  | append_singleton v b => simp [mirror, bit]

private lemma mirror_trace
    (ih : ∀ u : Word, u.length < n → Mixed u → walk (mirror u) = mirror (walk u))
    (hm : Mixed v) (hl : v.length < n) (k : ℕ) :
    trace walk (mirror v) k = mirror (trace walk v k) := by
  induction k generalizing v with
  | zero => rfl
  | succ k hk =>
    rw [trace, trace, mirror_bit hm, ih v hl hm,
      hk (mixed_step hm) (Nat.lt_of_le_of_lt (length_le v) hl)]
    rfl

theorem symmetry (h : Mixed w) : walk (mirror w) = mirror (walk w) := by
  induction he : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    have below : ∀ u : Word, u.length < n → Mixed u → walk (mirror u) = mirror (walk u) :=
      fun u l m => ih _ l m rfl
    have bound (u : Word) (hu : u.length = n) (m : Mixed u) :
        (walk (mirror u)).length ≤ (walk u).length := by
      by_cases l : (walk u).length < n
      · have p : trace walk (mirror (walk u)) (mirror u).length = mirror u := by
          rw [mirror_length, mirror_trace below (mixed_step m) l, valid u]
        simpa only [mirror_length] using minimal p
      · have p := length_le (mirror u)
        rw [mirror_length] at p
        omega
    have le := bound w he h
    have ge := bound (mirror w) ((mirror_length w).trans he) (mirror_mixed h)
    rw [mirror_twice] at ge
    have eq := Nat.le_antisymm le ge
    rcases Nat.eq_or_lt_of_le (length_le w) with e | l
    · rw [rotation valid _ (eq.trans (e.trans (mirror_length w).symm)), rotation valid _ e]
      cases w <;> simp [mirror, spin]
    · have p : trace walk (mirror (walk w)) (mirror w).length = mirror w := by
        rw [mirror_length, mirror_trace below (mixed_step h) (by omega), valid w]
      exact forced valid valid (valid (mirror w)) p (eq.trans (mirror_length _).symm)
        (length_le _)

/-! ## Numeric form of the conclusions -/

def Mersenne (n : ℕ) := ∃ k : ℕ, 0 < k ∧ n + 1 = 2 ^ k

def Power (n : ℕ) := ∃ k : ℕ, 0 < k ∧ n = 2 ^ k

def Reaches (w : Word) (n : ℕ) := ∃ k : ℕ, value (walk^[k] w) = n

private lemma upper (n : ℕ) : value (List.replicate n true) + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', value_snoc, Bool.toNat_true, Nat.pow_succ _ (n + 1)]
    omega

private lemma lower (n : ℕ) : value (List.replicate n false) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', value_snoc, Bool.toNat_false, ih, Nat.pow_succ]
    omega

private lemma is_upper : Mersenne (value w) ↔ ∃ k, w = List.replicate k true := by
  constructor
  · rintro ⟨_ | k, h, e⟩
    · omega
    · exact ⟨k, unique (Nat.add_right_cancel (e.trans (upper k).symm))⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, Nat.succ_pos _, upper k⟩

private lemma is_lower : Power (value w) ↔ ∃ k, w = List.replicate (k + 1) false := by
  constructor
  · rintro ⟨_ | k, h, e⟩
    · omega
    · exact ⟨k, unique (e.trans (lower _).symm)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, Nat.succ_pos _, lower _⟩

private lemma mixed_iff : Mixed w ↔ ¬Mersenne (value w) ∧ ¬Power (value w) := by
  rw [is_upper, is_lower]
  constructor
  · intro h
    constructor <;> rintro ⟨k, rfl⟩ <;> simp [Mixed] at h
  · intro h
    by_contra! e
    exact (monochrome e).elim h.1 h.2

private lemma mixed_orbit_iff (w : Word) (k : ℕ) : Mixed (walk^[k] w) ↔ Mixed w := by
  refine ⟨?_, fun h => mixed_orbit h k⟩
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro h
    apply ih
    by_contra! e
    rcases monochrome e with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [hn, ones] at h
      simp [Mixed] at h
    · rw [hn, zeros] at h
      simp [Mixed] at h

theorem reflection (h : 2 < value (walk w)) : mirror (walk w) = walk (mirror w) := by
  apply Eq.symm
  apply symmetry
  by_contra! e
  rcases monochrome e with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [ones] at h
    contradiction
  · rw [zeros] at h
    exact (Nat.lt_irrefl 2 h).elim

private lemma step_one_iff : walk w = [] ↔ Mersenne (value w) := by
  rw [is_upper]
  constructor
  · intro e
    have t := valid w
    rw [e, fixed_trace one] at t
    exact ⟨w.length, t.symm⟩
  · rintro ⟨k, rfl⟩
    exact ones k

private lemma step_two_iff : walk w = [false] ↔ Power (value w) := by
  rw [is_lower]
  constructor
  · intro e
    have t := valid w
    rw [e, fixed_trace two] at t
    have h := length_le w
    rw [e] at h
    refine ⟨w.length - 1, ?_⟩
    rw [Nat.sub_add_cancel (show 1 ≤ w.length from h)]
    exact t.symm
  · rintro ⟨k, rfl⟩
    exact zeros k

private lemma hits_fixed (he : walk v = v) (hv : ¬Mixed v) :
    Reaches w (value v) ↔ walk w = v := by
  constructor
  · rintro ⟨k, hk⟩
    have h := unique hk
    have e : ¬Mixed w := fun m => hv (h ▸ mixed_orbit m k)
    have stable_after : walk (walk w) = walk w := by
      rcases monochrome e with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [ones, one]
      · rw [zeros, two]
    have hh : walk^[k + 1] w = v := by rw [Function.iterate_succ_apply', h, he]
    rw [Function.iterate_succ_apply, Function.iterate_fixed stable_after] at hh
    exact hh
  · exact fun h => ⟨1, congrArg value h⟩

theorem classification (w : Word) :
    (Reaches w 1 ↔ Mersenne (value w)) ∧
    (Reaches w 2 ↔ Power (value w)) ∧
    (Reaches w 5 ∨ Reaches w 6 ↔ ¬Mersenne (value w) ∧ ¬Power (value w)) := by
  refine ⟨(hits_fixed one (by simp [Mixed])).trans step_one_iff,
    (hits_fixed two (by simp [Mixed])).trans step_two_iff, ?_⟩
  rw [← mixed_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · have e : walk^[k] w = pair true := unique hk
      rw [← mixed_orbit_iff w k, e]
      simp [Mixed, pair]
    · have e : walk^[k] w = pair false := unique hk
      rw [← mixed_orbit_iff w k, e]
      simp [Mixed, pair]
  · intro h
    obtain ⟨k, b, hk⟩ := reaches_pair h
    cases b
    · exact Or.inr ⟨k, by rw [hk]; rfl⟩
    · exact Or.inl ⟨k, by rw [hk]; rfl⟩

theorem mirror_value (w : Word) :
    value w + value (mirror w) + 1 = 3 * 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton t b ih =>
    have eq : mirror (t ++ [b]) = mirror t ++ [!b] := by simp [mirror]
    rw [eq, value_snoc, value_snoc, List.length_append, List.length_singleton, Nat.pow_succ]
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> omega

theorem unique_first (h : First f) : f = walk := by
  funext w
  induction he : value w using Nat.strong_induction_on generalizing w with
  | h n ih =>
    have prior : ∀ u, value u < value w → f u = walk u :=
      fun u hu => ih (value u) (he ▸ hu) u rfl
    exact unique (Nat.le_antisymm (h.2 walk valid w prior)
      (first.2 f h.1 w (fun u hu => (prior u hu).symm)))

end ParityWalk
