import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# Angelini's product of two digits (OEIS A171943)

For any two natural seeds, the recurrence is eventually constant. The argument
rules out escape across a finite list of leading-digit intervals, at every
sufficiently large scale in one congruence class. The witness data at the end
are checked by kernel reduction. No simulated trajectory is assumed complete.
-/

namespace DigitProduct

def leading (n : ℕ) := n / 10 ^ Nat.log 10 n

def Follows (f : ℕ → ℕ) : Prop :=
  ∀ i, f (i + 2) = f (i + 1) + (f i % 10) * leading (f (i + 1))

def Settles (f : ℕ → ℕ) : Prop := ∃ n, ∀ j ≥ n, f j = f n

variable {f : ℕ → ℕ} {p w d : ℕ}

lemma leading_lt (n : ℕ) : leading n < 10 := by
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
  simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) n

lemma leading_in {x : ℕ} (hp : ∃ e : ℕ, p = 10 ^ (e + 1))
    (hd : 1 ≤ d) (hu : d < 10) (hl : d * p ≤ x) (hr : x < (d + 1) * p) :
    leading x = d := by
  obtain ⟨e, rfl⟩ := hp
  have h₁ := (Nat.mul_le_mul_right (10 ^ (e + 1)) hd).trans hl
  rw [one_mul] at h₁
  have h₂ := hr.trans_le (Nat.mul_le_mul_right _ (show d + 1 ≤ 10 by omega))
  rw [← pow_succ'] at h₂
  unfold leading
  rw [Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂]
  exact Nat.div_eq_of_lt_le hl hr

lemma increasing (hf : Follows f) : Monotone (fun i => f (i + 1)) := by
  apply monotone_nat_of_le_succ
  intro i
  change f (i + 1) ≤ f (i + 2)
  rw [hf]
  exact Nat.le_add_right _ _

lemma escapes (hf : Follows f) (h : ¬ Settles f) (b : ℕ) :
    ∃ i, b ≤ f (i + 1) := by
  induction b with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨i, hi⟩ := ih
    by_contra! hb
    apply h
    refine ⟨i + 1, ?_⟩
    rintro (_ | j) hj
    · omega
    · exact le_antisymm ((Nat.le_of_lt_succ (hb j)).trans hi)
        (increasing hf (Nat.le_of_succ_le_succ hj))

lemma halt (hf : Follows f) {i : ℕ} (h₁ : f i % 10 = 0) (h₂ : f (i + 1) % 10 = 0) :
    Settles f := by
  have h (j : ℕ) : f (i + j) % 10 = 0 ∧ f (i + j + 1) = f (i + 1) := by
    induction j with
    | zero => exact ⟨h₁, rfl⟩
    | succ j ih =>
      rw [← Nat.add_assoc]
      refine ⟨ih.2 ▸ h₂, ?_⟩
      rw [show i + j + 1 + 1 = i + j + 2 by omega, hf, ih.1, zero_mul, add_zero, ih.2]
  refine ⟨i + 1, fun k hk => ?_⟩
  simpa only [show i + (k - (i + 1)) + 1 = k by omega] using (h (k - (i + 1))).2

/-! ## Translation within a constant leading-digit interval -/

/-- Previous units digit and the offset of the current term from the left endpoint. -/
abbrev State := ℕ × ℕ

def Visit (f : ℕ → ℕ) (base : ℕ) (s : State) : Prop :=
  ∃ i, f i % 10 = s.1 ∧ f (i + 1) = base + s.2

def tick (d : ℕ) (s : State) : State := (s.2 % 10, s.2 + s.1 * d)

def shift (s : State) (z : ℕ) : State := (s.1, s.2 + z)

/-- Finite runs using a single digit, before checking their upper endpoint. -/
inductive Moves (d : ℕ) (s : State) : State → Prop
  | start : Moves d s s
  | more {t} : Moves d s t → Moves d s (tick d t)

variable {s t u : State}

lemma Moves.mono (h : Moves d s t) : s.2 ≤ t.2 := by
  induction h with
  | start => exact le_rfl
  | more _ ih => exact ih.trans (Nat.le_add_right _ _)

lemma Moves.trans (h : Moves d s t) (g : Moves d t u) : Moves d s u := by
  induction g with
  | start => exact h
  | more _ ih => exact ih.more

lemma Moves.translate (h : Moves d s t) {z : ℕ} (hz : 10 ∣ z) :
    Moves d (shift s z) (shift t z) := by
  induction h with
  | start => exact .start
  | @more t _ ih =>
    have he : shift (tick d t) z = tick d (shift t z) := by
      simp only [tick, shift, Prod.mk.injEq]
      have := Nat.mod_eq_zero_of_dvd hz
      omega
    rw [he]
    exact ih.more

lemma Moves.loop {r z : ℕ} (h : Moves d s (shift s r)) (hr : 10 ∣ r)
    (hz : r ∣ z) : Moves d s (shift s z) := by
  obtain ⟨n, rfl⟩ := hz
  induction n with
  | zero =>
    simp only [mul_zero, show shift s 0 = s by simp [shift]]
    exact .start
  | succ n ih =>
    have h' := h.translate (dvd_mul_of_dvd_left hr n)
    have he : shift (shift s r) (r * n) = shift s (r * (n + 1)) := by
      simp [shift, mul_add, add_comm, add_left_comm, add_assoc]
    rw [he] at h'
    exact ih.trans h'

/-! ## A family of widths and the first crossing -/

/-- All strides used in the certificate divide this single modulus. -/
def modulus : ℕ := 23284800

/-- A genuine power-of-ten width p and its finite representative w. -/
structure Scale (p w : ℕ) : Prop where
  power : ∃ e : ℕ, p = 10 ^ (e + 1)
  le : w ≤ p
  residue : w ≡ p [MOD modulus]

lemma Scale.units (hp : Scale p w) : 10 ∣ p := by
  obtain ⟨e, rfl⟩ := hp.power
  rw [pow_succ']
  exact dvd_mul_right _ _

lemma Scale.next (hp : Scale p w) : Scale (10 * p) (10 * w) := by
  obtain ⟨e, he⟩ := hp.power
  exact ⟨⟨e + 1, by rw [he, pow_succ' 10 (e + 1)]⟩,
    Nat.mul_le_mul_left 10 hp.le, hp.residue.mul_left 10⟩

lemma scales (m : ℕ) : Scale (10 ^ (10 + 42 * m)) (10 ^ 10) := by
  refine ⟨⟨9 + 42 * m, by congr 1; omega⟩, Nat.pow_le_pow_right (by decide) (by omega), ?_⟩
  induction m with
  | zero => exact Nat.ModEq.refl _
  | succ m ih =>
    rw [show 10 + 42 * (m + 1) = 10 + 42 * m + 42 by omega, pow_add]
    have h : 10 ^ 10 ≡ 10 ^ 10 * 10 ^ 42 [MOD modulus] := by decide
    exact h.trans (ih.mul_right _)

/-- At a sufficiently distant first crossing of 2p the preceding leading digit
has to be 1. Even though the general step bound is 81, the overshoot is at most 8. -/
lemma entry (hf : Follows f) (hn : ¬ Settles f) (hp : Scale p (10 ^ 10))
    (hi : f 1 < p) : ∃ a < 10, ∃ b < 9, Visit f (2 * p) (a, b) := by
  have hex := escapes hf hn (2 * p)
  let j := Nat.find hex
  have hj : 2 * p ≤ f (j + 1) := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h
    rw [h] at hj
    change 2 * p ≤ f 1 at hj
    omega
  obtain ⟨i, h⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hl : f (i + 1) < 2 * p :=
    Nat.lt_of_not_le (Nat.find_min hex (show i < j by omega))
  rw [h, hf i] at hj
  have bound : f i % 10 * leading (f (i + 1)) ≤ 9 * 9 :=
    Nat.mul_le_mul (by omega) (Nat.le_of_lt_succ (leading_lt _))
  have hw := hp.le
  have he := leading_in hp.power (by decide : 1 ≤ 1) (by decide) (by omega) hl
  rw [he, mul_one] at hj
  refine ⟨f (i + 1) % 10, Nat.mod_lt _ (by decide), f (i + 2) - 2 * p, ?_, i + 1, rfl, ?_⟩
  · rw [hf i, he, mul_one]
    omega
  · change f (i + 2) = 2 * p + (f (i + 2) - 2 * p)
    rw [hf i, he, mul_one]
    omega

structure Block (d p w : ℕ) : Prop where
  scale : Scale p w
  lo : 1 ≤ d
  hi : d < 10

lemma Block.advance (hb : Block d p w) (hf : Follows f)
    (hs : Visit f (d * p) s) (hl : s.2 < p) : Visit f (d * p) (tick d s) := by
  obtain ⟨i, ha, hv⟩ := hs
  have he : leading (f (i + 1)) = d := by
    apply leading_in hb.scale.power hb.lo hb.hi
    · omega
    rw [add_mul, one_mul]
    omega
  have hu := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hb.scale.units d)
  refine ⟨i + 1, ?_, ?_⟩
  · change f (i + 1) % 10 = s.2 % 10
    omega
  · change f (i + 2) = d * p + (s.2 + s.1 * d)
    rw [hf, ha, he, hv, add_assoc]

lemma Block.run (hb : Block d p w) (hf : Follows f)
    (hs : Visit f (d * p) s) (h : Moves d s t) (ht : t.2 < p) :
    Visit f (d * p) t := by
  induction h with
  | start => exact hs
  | more _ ih =>
    have hl := lt_of_le_of_lt (Nat.le_add_right _ _) ht
    exact hb.advance hf (ih hl) hl

/-! ## Checking one finite instruction -/

def walk (d : ℕ) (s : State) : ℕ → State
  | 0 => s
  | n + 1 => tick d (walk d s n)

lemma moves (d : ℕ) (s : State) (n : ℕ) : Moves d s (walk d s n) := by
  induction n with
  | zero => exact .start
  | succ _ ih => exact ih.more

/-- First reach a digit cycle. Record its length, how many steps of the last
copy precede the crossing, and the boundary offset before padding.
A zero digit pair needs only the prefix length. -/
structure Hint where
  start : State
  pre : ℕ
  period : ℕ
  tail : ℕ
  cut : ℕ

def check (d w : ℕ) (next : List Hint) (h : Hint) : Bool :=
  let q := walk d h.start h.pre
  if q.1 = 0 ∧ q.2 % 10 = 0 then decide (q.2 < w)
  else
    let endCycle := walk d q h.period
    let r := endCycle.2 - q.2
    let t := walk d q h.tail
    let u := tick d t
    endCycle == shift q r && r % 10 == 0 && modulus % r == 0 &&
      decide (h.cut ≤ w) && (w - h.cut) % r == 0 &&
      decide (t.2 < h.cut) && decide (h.cut ≤ u.2) &&
      (next.map Hint.start).contains (u.1, u.2 - h.cut)

/-- Pad a run by whole cycles, leaving only a short verified crossing. -/
lemma Block.cross (hb : Block d p w) (hf : Follows f)
    (hs : Visit f (d * p) s) {q : State} {r c : ℕ}
    (pre : Moves d s q) (cyc : Moves d q (shift q r))
    (tail : Moves d q t) (hr : 10 ∣ r) (hrm : r ∣ modulus)
    (hc : c ≤ w) (hw : r ∣ w - c) (ht : t.2 < c) (hu : c ≤ (tick d t).2) :
    Visit f ((d + 1) * p) ((tick d t).1, (tick d t).2 - c) := by
  have hl := hb.scale.le
  have hrp : r ∣ p - c := by
    have h := hrm.trans ((Nat.modEq_iff_dvd' hl).mp hb.scale.residue)
    rw [show p - c = p - w + (w - c) by omega]
    exact Nat.dvd_add h hw
  have hz := hr.trans hrp
  have padded := (pre.trans (cyc.loop hr hrp)).trans (tail.translate hz)
  have hlt : (shift t (p - c)).2 < p := by
    change t.2 + (p - c) < p
    omega
  have hlast := hb.advance hf (hb.run hf hs padded hlt) hlt
  obtain ⟨i, ha, hv⟩ := hlast
  refine ⟨i, ?_, ?_⟩
  · simp only [tick, shift] at ha ⊢
    have := Nat.mod_eq_zero_of_dvd hz
    omega
  · simp only [tick, shift, add_mul, one_mul] at hv hu ⊢
    omega

lemma Block.check_sound (hb : Block d p w) (hf : Follows f) (hn : ¬ Settles f)
    {next : List Hint} {h : Hint} (hc : check d w next h = true)
    (hs : Visit f (d * p) h.start) :
    ∃ h' ∈ next, Visit f ((d + 1) * p) h'.start := by
  have pre := moves d h.start h.pre
  dsimp only [check] at hc
  split at hc
  next hq =>
    exfalso
    have hl := (of_decide_eq_true hc).trans_le hb.scale.le
    obtain ⟨i, ha, hv⟩ := hb.run hf hs pre hl
    have hu := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hb.scale.units d)
    apply hn
    exact halt hf (ha.trans hq.1) (by omega)
  next =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem,
      List.mem_map] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨he, hr⟩, hm⟩, hw⟩, hz⟩, ht⟩, hu⟩, h', hmem, he'⟩ := hc
    have cyc := moves d (walk d h.start h.pre) h.period
    rw [he] at cyc
    refine ⟨h', hmem, ?_⟩
    rw [he']
    exact hb.cross hf hs pre cyc (moves _ _ h.tail) (Nat.dvd_of_mod_eq_zero hr)
      (Nat.dvd_of_mod_eq_zero hm) hw (Nat.dvd_of_mod_eq_zero hz) ht hu

/-- Each list describes possible entries to one leading-digit interval.
The empty list of remaining intervals admits no entry states. -/
def valid (d w : ℕ) : List (List Hint) → Bool
  | [] => true
  | l :: ls =>
    l.all (check d w (ls.headD [])) &&
      if d = 9 then valid 1 (10 * w) ls else valid (d + 1) w ls

lemma no_escape (hf : Follows f) (hn : ¬ Settles f) (hb : Block d p w)
    (ls : List (List Hint)) (hc : valid d w ls = true)
    (hs : ∃ h ∈ ls.headD [], Visit f (d * p) h.start) : False := by
  induction ls generalizing d p w with
  | nil => simp at hs
  | cons l ls ih =>
    obtain ⟨h, hm, hv⟩ := hs
    rw [valid, Bool.and_eq_true] at hc
    have hnxt := hb.check_sound hf hn (List.all_eq_true.mp hc.1 h hm) hv
    have rest := hc.2
    split at rest
    next hd =>
      subst d
      have hb' : Block 1 (10 * p) (10 * w) := ⟨hb.scale.next, by decide, by decide⟩
      apply ih hb' rest
      rwa [one_mul]
    next hd =>
      have := hb.hi
      exact ih ⟨hb.scale, by omega, by omega⟩ rest hnxt

def covers (xs : List Hint) : Bool :=
  (List.range 10).all fun a =>
    (List.range 9).all fun b => (xs.map Hint.start).contains (a, b)

theorem certificate_sound {ls : List (List Hint)} (hc : valid 2 (10 ^ 10) ls = true)
    (hi : covers (ls.headD []) = true) (hf : Follows f) : Settles f := by
  by_contra hn
  have hp := scales (f 1)
  have hl : f 1 < 10 ^ (10 + 42 * f 1) :=
    lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 10))
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨a, ha, b, hb, hv⟩ := entry hf hn hp hl
  simp only [covers, List.all_eq_true, List.mem_range, List.contains_iff_mem, List.mem_map] at hi
  obtain ⟨h, hmem, he⟩ := hi a ha b hb
  apply no_escape hf hn ⟨hp, by decide, by decide⟩ ls hc
  exact ⟨h, hmem, by rwa [he]⟩

/-! ## Finite witness, regenerated by check_certificate.py -/

private def witness : List (List Hint) :=
  [[⟨(0, 0), 0, 0, 0, 0⟩,
    ⟨(0, 1), 1, 4, 3, 20⟩,
    ⟨(0, 2), 0, 4, 3, 20⟩,
    ⟨(0, 3), 1, 4, 3, 40⟩,
    ⟨(0, 4), 0, 4, 2, 20⟩,
    ⟨(0, 5), 1, 1, 0, 10⟩,
    ⟨(0, 6), 0, 4, 3, 40⟩,
    ⟨(0, 7), 1, 4, 3, 40⟩,
    ⟨(0, 8), 0, 4, 2, 40⟩,
    ⟨(1, 0), 1, 4, 3, 20⟩,
    ⟨(1, 1), 0, 4, 3, 20⟩,
    ⟨(1, 2), 1, 4, 3, 40⟩,
    ⟨(1, 3), 0, 4, 2, 20⟩,
    ⟨(1, 4), 1, 2, 1, 20⟩,
    ⟨(1, 5), 0, 4, 3, 40⟩,
    ⟨(1, 6), 1, 4, 3, 40⟩,
    ⟨(1, 7), 0, 4, 2, 40⟩,
    ⟨(1, 8), 1, 4, 3, 40⟩,
    ⟨(2, 0), 0, 4, 3, 20⟩,
    ⟨(2, 1), 1, 4, 3, 40⟩,
    ⟨(2, 2), 0, 4, 2, 20⟩,
    ⟨(2, 3), 1, 2, 1, 20⟩,
    ⟨(2, 4), 0, 4, 3, 40⟩,
    ⟨(2, 5), 1, 4, 2, 40⟩,
    ⟨(2, 6), 0, 4, 1, 20⟩,
    ⟨(2, 7), 1, 4, 3, 40⟩,
    ⟨(2, 8), 0, 2, 1, 20⟩,
    ⟨(3, 0), 1, 4, 3, 40⟩,
    ⟨(3, 1), 0, 4, 3, 40⟩,
    ⟨(3, 2), 1, 2, 1, 20⟩,
    ⟨(3, 3), 0, 4, 3, 40⟩,
    ⟨(3, 4), 1, 4, 3, 40⟩,
    ⟨(3, 5), 0, 4, 1, 20⟩,
    ⟨(3, 6), 1, 4, 3, 40⟩,
    ⟨(3, 7), 0, 2, 1, 20⟩,
    ⟨(3, 8), 1, 4, 3, 40⟩,
    ⟨(4, 0), 0, 4, 3, 40⟩,
    ⟨(4, 1), 1, 2, 1, 20⟩,
    ⟨(4, 2), 0, 4, 3, 20⟩,
    ⟨(4, 3), 1, 4, 3, 40⟩,
    ⟨(4, 4), 0, 4, 1, 20⟩,
    ⟨(4, 5), 1, 4, 3, 40⟩,
    ⟨(4, 6), 0, 2, 1, 20⟩,
    ⟨(4, 7), 1, 4, 2, 40⟩,
    ⟨(4, 8), 0, 4, 2, 40⟩,
    ⟨(5, 0), 1, 0, 0, 0⟩,
    ⟨(5, 1), 0, 4, 3, 20⟩,
    ⟨(5, 2), 1, 4, 1, 20⟩,
    ⟨(5, 3), 0, 4, 3, 40⟩,
    ⟨(5, 4), 1, 4, 0, 20⟩,
    ⟨(5, 5), 0, 1, 0, 10⟩,
    ⟨(5, 6), 1, 4, 1, 40⟩,
    ⟨(5, 7), 0, 4, 2, 40⟩,
    ⟨(5, 8), 1, 4, 1, 40⟩,
    ⟨(6, 0), 0, 4, 3, 20⟩,
    ⟨(6, 1), 1, 4, 1, 20⟩,
    ⟨(6, 2), 0, 4, 3, 40⟩,
    ⟨(6, 3), 1, 4, 0, 20⟩,
    ⟨(6, 4), 0, 2, 1, 20⟩,
    ⟨(6, 5), 1, 4, 1, 40⟩,
    ⟨(6, 6), 0, 4, 2, 40⟩,
    ⟨(6, 7), 1, 4, 1, 40⟩,
    ⟨(6, 8), 0, 4, 3, 40⟩,
    ⟨(7, 0), 1, 4, 1, 20⟩,
    ⟨(7, 1), 0, 4, 3, 40⟩,
    ⟨(7, 2), 1, 4, 0, 20⟩,
    ⟨(7, 3), 0, 2, 1, 20⟩,
    ⟨(7, 4), 1, 4, 1, 40⟩,
    ⟨(7, 5), 0, 4, 2, 40⟩,
    ⟨(7, 6), 1, 4, 3, 40⟩,
    ⟨(7, 7), 0, 4, 3, 40⟩,
    ⟨(7, 8), 1, 2, 1, 40⟩,
    ⟨(8, 0), 0, 4, 3, 40⟩,
    ⟨(8, 1), 1, 4, 2, 40⟩,
    ⟨(8, 2), 0, 2, 1, 20⟩,
    ⟨(8, 3), 1, 4, 1, 40⟩,
    ⟨(8, 4), 0, 4, 3, 40⟩,
    ⟨(8, 5), 1, 4, 3, 40⟩,
    ⟨(8, 6), 0, 4, 3, 40⟩,
    ⟨(8, 7), 1, 2, 1, 40⟩,
    ⟨(8, 8), 0, 4, 1, 40⟩,
    ⟨(9, 0), 1, 4, 2, 40⟩,
    ⟨(9, 1), 0, 2, 1, 20⟩,
    ⟨(9, 2), 1, 4, 3, 40⟩,
    ⟨(9, 3), 0, 4, 3, 40⟩,
    ⟨(9, 4), 1, 4, 3, 40⟩,
    ⟨(9, 5), 0, 4, 3, 40⟩,
    ⟨(9, 6), 1, 2, 1, 40⟩,
    ⟨(9, 7), 0, 4, 2, 40⟩,
    ⟨(9, 8), 1, 4, 0, 40⟩],
   [⟨(0, 2), 0, 24, 9, 100⟩,
    ⟨(0, 6), 0, 24, 9, 100⟩,
    ⟨(1, 1), 0, 24, 7, 100⟩,
    ⟨(1, 5), 0, 24, 18, 280⟩,
    ⟨(1, 9), 0, 24, 19, 280⟩,
    ⟨(2, 0), 0, 24, 10, 100⟩,
    ⟨(2, 4), 0, 24, 9, 100⟩,
    ⟨(2, 8), 0, 24, 7, 100⟩,
    ⟨(3, 1), 0, 24, 12, 100⟩,
    ⟨(3, 3), 0, 24, 10, 100⟩,
    ⟨(3, 7), 0, 24, 18, 280⟩,
    ⟨(3, 11), 0, 24, 12, 100⟩,
    ⟨(4, 0), 0, 24, 9, 100⟩,
    ⟨(4, 2), 0, 24, 8, 100⟩,
    ⟨(4, 6), 0, 24, 5, 100⟩,
    ⟨(4, 10), 0, 24, 8, 100⟩,
    ⟨(5, 1), 0, 24, 17, 280⟩,
    ⟨(5, 3), 0, 24, 18, 280⟩,
    ⟨(5, 5), 0, 3, 0, 10⟩,
    ⟨(5, 13), 0, 24, 17, 280⟩,
    ⟨(6, 0), 0, 24, 8, 100⟩,
    ⟨(6, 2), 0, 24, 10, 100⟩,
    ⟨(6, 4), 0, 24, 8, 100⟩,
    ⟨(6, 8), 0, 24, 5, 100⟩,
    ⟨(6, 12), 0, 24, 7, 100⟩,
    ⟨(7, 1), 0, 24, 17, 280⟩,
    ⟨(7, 3), 0, 24, 18, 280⟩,
    ⟨(7, 7), 0, 24, 3, 100⟩,
    ⟨(7, 11), 0, 24, 16, 280⟩,
    ⟨(7, 15), 0, 24, 17, 280⟩,
    ⟨(8, 0), 0, 24, 6, 100⟩,
    ⟨(8, 2), 0, 24, 7, 100⟩,
    ⟨(8, 4), 0, 24, 6, 100⟩,
    ⟨(8, 6), 0, 24, 5, 100⟩,
    ⟨(8, 10), 0, 24, 5, 100⟩,
    ⟨(8, 14), 0, 24, 6, 100⟩,
    ⟨(9, 1), 0, 24, 17, 280⟩,
    ⟨(9, 3), 0, 24, 5, 100⟩,
    ⟨(9, 5), 0, 24, 18, 280⟩,
    ⟨(9, 7), 0, 24, 17, 280⟩,
    ⟨(9, 9), 0, 24, 6, 100⟩,
    ⟨(9, 17), 0, 24, 16, 280⟩],
   [⟨(0, 2), 0, 6, 5, 80⟩,
    ⟨(0, 4), 0, 6, 5, 80⟩,
    ⟨(0, 8), 0, 6, 4, 80⟩,
    ⟨(0, 17), 1, 6, 0, 40⟩,
    ⟨(1, 3), 0, 6, 2, 40⟩,
    ⟨(1, 5), 0, 6, 2, 40⟩,
    ⟨(1, 18), 1, 6, 0, 40⟩,
    ⟨(2, 4), 0, 6, 3, 40⟩,
    ⟨(2, 16), 0, 6, 1, 40⟩,
    ⟨(3, 0), 1, 6, 5, 80⟩,
    ⟨(3, 2), 1, 6, 2, 40⟩,
    ⟨(3, 11), 0, 6, 3, 40⟩,
    ⟨(4, 1), 1, 6, 1, 40⟩,
    ⟨(4, 6), 0, 6, 1, 40⟩,
    ⟨(4, 8), 0, 6, 1, 40⟩,
    ⟨(5, 3), 0, 6, 2, 40⟩,
    ⟨(5, 4), 1, 6, 3, 80⟩,
    ⟨(5, 9), 0, 6, 1, 40⟩,
    ⟨(5, 10), 1, 0, 0, 0⟩,
    ⟨(5, 16), 1, 6, 1, 80⟩,
    ⟨(6, 0), 0, 6, 5, 80⟩,
    ⟨(6, 2), 0, 6, 2, 40⟩,
    ⟨(6, 8), 0, 6, 1, 40⟩,
    ⟨(6, 14), 0, 6, 1, 40⟩,
    ⟨(6, 17), 1, 6, 5, 160⟩,
    ⟨(7, 3), 0, 6, 1, 40⟩,
    ⟨(7, 21), 0, 6, 0, 40⟩,
    ⟨(8, 0), 0, 6, 5, 80⟩,
    ⟨(8, 2), 0, 6, 1, 40⟩,
    ⟨(8, 4), 0, 6, 1, 40⟩,
    ⟨(8, 6), 0, 6, 1, 40⟩,
    ⟨(8, 7), 1, 6, 0, 40⟩,
    ⟨(8, 9), 1, 6, 5, 160⟩,
    ⟨(8, 16), 0, 6, 0, 40⟩,
    ⟨(9, 0), 1, 6, 2, 80⟩,
    ⟨(9, 2), 1, 6, 0, 40⟩,
    ⟨(9, 10), 1, 6, 2, 80⟩,
    ⟨(9, 14), 1, 6, 2, 80⟩],
   [⟨(0, 2), 1, 1, 0, 10⟩,
    ⟨(0, 4), 1, 1, 0, 20⟩,
    ⟨(0, 12), 1, 1, 0, 20⟩,
    ⟨(0, 14), 1, 1, 0, 20⟩,
    ⟨(1, 3), 1, 3, 1, 60⟩,
    ⟨(1, 9), 1, 3, 2, 100⟩,
    ⟨(2, 0), 1, 0, 0, 0⟩,
    ⟨(2, 6), 1, 1, 0, 40⟩,
    ⟨(2, 14), 1, 1, 0, 40⟩,
    ⟨(2, 24), 1, 1, 0, 40⟩,
    ⟨(4, 2), 1, 1, 0, 30⟩,
    ⟨(4, 8), 1, 1, 0, 40⟩,
    ⟨(4, 16), 1, 1, 0, 40⟩,
    ⟨(4, 18), 1, 1, 0, 40⟩,
    ⟨(5, 7), 1, 3, 2, 80⟩,
    ⟨(6, 0), 1, 0, 0, 0⟩,
    ⟨(6, 8), 1, 1, 0, 40⟩,
    ⟨(6, 10), 1, 0, 0, 0⟩,
    ⟨(6, 12), 1, 1, 0, 50⟩,
    ⟨(6, 28), 1, 1, 0, 80⟩,
    ⟨(7, 1), 1, 3, 0, 40⟩,
    ⟨(7, 5), 1, 3, 0, 50⟩,
    ⟨(8, 0), 1, 0, 0, 0⟩,
    ⟨(8, 6), 1, 1, 0, 70⟩,
    ⟨(8, 14), 1, 1, 0, 60⟩,
    ⟨(8, 22), 1, 1, 0, 70⟩,
    ⟨(9, 1), 1, 3, 1, 80⟩,
    ⟨(9, 7), 1, 3, 0, 80⟩,
    ⟨(9, 25), 1, 3, 2, 100⟩,
    ⟨(9, 27), 1, 3, 0, 80⟩],
   [⟨(0, 15), 1, 1, 0, 40⟩,
    ⟨(1, 1), 0, 20, 14, 400⟩,
    ⟨(2, 2), 0, 20, 7, 160⟩,
    ⟨(2, 7), 1, 20, 14, 400⟩,
    ⟨(2, 27), 1, 20, 14, 400⟩,
    ⟨(3, 3), 0, 20, 11, 400⟩,
    ⟨(4, 4), 0, 20, 7, 160⟩,
    ⟨(4, 14), 0, 20, 7, 160⟩,
    ⟨(5, 20), 1, 0, 0, 0⟩,
    ⟨(6, 1), 1, 20, 12, 400⟩,
    ⟨(6, 6), 0, 20, 5, 160⟩,
    ⟨(6, 26), 0, 20, 5, 160⟩,
    ⟨(7, 32), 1, 20, 4, 160⟩,
    ⟨(8, 18), 0, 20, 3, 160⟩,
    ⟨(8, 28), 0, 20, 2, 160⟩,
    ⟨(8, 38), 0, 20, 2, 160⟩,
    ⟨(9, 24), 1, 20, 2, 160⟩],
   [⟨(0, 2), 0, 4, 3, 60⟩,
    ⟨(0, 14), 0, 4, 2, 60⟩,
    ⟨(4, 0), 0, 4, 2, 60⟩,
    ⟨(4, 10), 0, 4, 2, 60⟩,
    ⟨(5, 5), 0, 3, 1, 60⟩,
    ⟨(5, 27), 0, 12, 6, 200⟩,
    ⟨(6, 0), 0, 4, 3, 60⟩,
    ⟨(6, 10), 0, 4, 2, 60⟩,
    ⟨(6, 22), 0, 4, 0, 60⟩,
    ⟨(7, 27), 0, 12, 3, 200⟩,
    ⟨(8, 10), 0, 4, 0, 60⟩,
    ⟨(8, 26), 0, 4, 0, 60⟩,
    ⟨(8, 46), 0, 4, 0, 60⟩,
    ⟨(9, 11), 0, 6, 4, 130⟩,
    ⟨(9, 33), 0, 12, 7, 340⟩,
    ⟨(9, 53), 0, 12, 5, 340⟩],
   [⟨(0, 6), 0, 24, 23, 800⟩,
    ⟨(0, 12), 0, 24, 23, 800⟩,
    ⟨(0, 15), 1, 1, 0, 40⟩,
    ⟨(1, 7), 0, 24, 15, 640⟩,
    ⟨(1, 30), 1, 24, 23, 800⟩,
    ⟨(2, 4), 0, 24, 23, 800⟩,
    ⟨(2, 6), 0, 24, 23, 800⟩,
    ⟨(2, 10), 0, 24, 23, 800⟩,
    ⟨(4, 43), 1, 24, 16, 640⟩,
    ⟨(6, 10), 0, 24, 23, 800⟩,
    ⟨(6, 22), 0, 24, 22, 800⟩,
    ⟨(6, 42), 0, 24, 22, 800⟩,
    ⟨(6, 49), 1, 24, 10, 640⟩,
    ⟨(7, 2), 1, 24, 20, 800⟩,
    ⟨(8, 24), 0, 24, 22, 800⟩,
    ⟨(8, 34), 0, 24, 20, 800⟩],
   [⟨(0, 2), 0, 6, 4, 100⟩,
    ⟨(0, 6), 0, 6, 2, 100⟩,
    ⟨(0, 12), 0, 6, 4, 100⟩,
    ⟨(0, 38), 0, 6, 1, 100⟩,
    ⟨(2, 4), 0, 6, 0, 10⟩,
    ⟨(2, 6), 0, 6, 0, 10⟩,
    ⟨(2, 8), 0, 6, 0, 10⟩,
    ⟨(2, 10), 0, 6, 2, 100⟩,
    ⟨(2, 26), 0, 6, 5, 280⟩,
    ⟨(4, 10), 0, 6, 2, 100⟩,
    ⟨(5, 15), 0, 3, 1, 100⟩,
    ⟨(6, 10), 0, 6, 2, 100⟩,
    ⟨(7, 19), 0, 6, 5, 280⟩,
    ⟨(9, 41), 0, 6, 5, 280⟩,
    ⟨(9, 71), 0, 6, 5, 280⟩],
   [⟨(0, 5), 0, 3, 1, 10⟩,
    ⟨(0, 14), 0, 20, 17, 80⟩,
    ⟨(2, 16), 0, 4, 1, 20⟩,
    ⟨(4, 0), 0, 20, 19, 80⟩,
    ⟨(4, 12), 0, 4, 2, 20⟩,
    ⟨(6, 0), 0, 20, 19, 80⟩,
    ⟨(6, 14), 0, 20, 18, 80⟩,
    ⟨(7, 9), 0, 60, 5, 40⟩,
    ⟨(8, 0), 0, 20, 19, 80⟩,
    ⟨(8, 10), 0, 20, 17, 80⟩,
    ⟨(8, 16), 0, 20, 16, 80⟩,
    ⟨(8, 20), 0, 20, 14, 80⟩,
    ⟨(9, 31), 0, 60, 0, 40⟩,
    ⟨(9, 61), 0, 60, 54, 320⟩],
   [⟨(1, 0), 1, 4, 3, 20⟩,
    ⟨(3, 2), 1, 2, 1, 20⟩,
    ⟨(4, 0), 0, 4, 3, 40⟩,
    ⟨(5, 0), 1, 0, 0, 0⟩,
    ⟨(6, 0), 0, 4, 3, 20⟩,
    ⟨(6, 2), 0, 4, 3, 40⟩,
    ⟨(6, 4), 0, 2, 1, 20⟩,
    ⟨(7, 3), 0, 2, 1, 20⟩,
    ⟨(8, 0), 0, 4, 3, 40⟩,
    ⟨(8, 4), 0, 4, 3, 40⟩,
    ⟨(8, 6), 0, 4, 3, 40⟩],
   [⟨(0, 2), 0, 24, 9, 100⟩,
    ⟨(2, 8), 0, 24, 7, 100⟩,
    ⟨(4, 0), 0, 24, 9, 100⟩,
    ⟨(6, 0), 0, 24, 8, 100⟩,
    ⟨(6, 2), 0, 24, 10, 100⟩,
    ⟨(6, 4), 0, 24, 8, 100⟩,
    ⟨(7, 3), 0, 24, 18, 280⟩,
    ⟨(8, 0), 0, 24, 6, 100⟩,
    ⟨(8, 4), 0, 24, 6, 100⟩,
    ⟨(8, 6), 0, 24, 5, 100⟩],
   [⟨(0, 8), 0, 6, 4, 80⟩,
    ⟨(6, 2), 0, 6, 2, 40⟩,
    ⟨(6, 8), 0, 6, 1, 40⟩,
    ⟨(6, 14), 0, 6, 1, 40⟩,
    ⟨(8, 0), 0, 6, 5, 80⟩,
    ⟨(8, 4), 0, 6, 1, 40⟩,
    ⟨(8, 6), 0, 6, 1, 40⟩,
    ⟨(8, 16), 0, 6, 0, 40⟩,
    ⟨(9, 2), 1, 6, 0, 40⟩],
   [⟨(2, 0), 1, 0, 0, 0⟩,
    ⟨(2, 24), 1, 1, 0, 40⟩,
    ⟨(4, 18), 1, 1, 0, 40⟩,
    ⟨(6, 8), 1, 1, 0, 40⟩,
    ⟨(6, 12), 1, 1, 0, 50⟩,
    ⟨(8, 0), 1, 0, 0, 0⟩,
    ⟨(8, 6), 1, 1, 0, 70⟩,
    ⟨(8, 14), 1, 1, 0, 60⟩,
    ⟨(8, 22), 1, 1, 0, 70⟩],
   [⟨(2, 2), 0, 20, 7, 160⟩,
    ⟨(4, 14), 0, 20, 7, 160⟩,
    ⟨(6, 6), 0, 20, 5, 160⟩,
    ⟨(8, 38), 0, 20, 2, 160⟩],
   [⟨(4, 10), 0, 4, 2, 40⟩,
    ⟨(6, 10), 0, 4, 0, 40⟩,
    ⟨(8, 10), 0, 4, 0, 40⟩,
    ⟨(8, 26), 0, 4, 0, 40⟩],
   [⟨(0, 12), 0, 24, 23, 800⟩,
    ⟨(0, 26), 0, 24, 22, 800⟩,
    ⟨(6, 42), 0, 24, 22, 800⟩,
    ⟨(8, 54), 0, 24, 20, 800⟩],
   [⟨(0, 12), 0, 6, 4, 100⟩,
    ⟨(0, 22), 0, 6, 4, 100⟩,
    ⟨(2, 10), 0, 6, 2, 100⟩,
    ⟨(2, 26), 0, 6, 2, 100⟩],
   [⟨(8, 0), 0, 20, 19, 80⟩,
    ⟨(8, 20), 0, 20, 14, 80⟩,
    ⟨(8, 30), 0, 20, 9, 80⟩,
    ⟨(8, 34), 0, 4, 0, 40⟩],
   [⟨(2, 0), 0, 4, 3, 20⟩,
    ⟨(4, 2), 0, 4, 3, 20⟩,
    ⟨(6, 0), 0, 4, 3, 20⟩,
    ⟨(8, 0), 0, 4, 3, 40⟩],
   [⟨(2, 0), 0, 24, 10, 100⟩,
    ⟨(4, 2), 0, 24, 8, 100⟩,
    ⟨(6, 0), 0, 24, 8, 100⟩,
    ⟨(8, 0), 0, 24, 6, 100⟩],
   [⟨(0, 4), 0, 6, 5, 80⟩,
    ⟨(0, 8), 0, 6, 4, 80⟩,
    ⟨(4, 8), 0, 6, 1, 40⟩,
    ⟨(6, 14), 0, 6, 1, 40⟩],
   [⟨(0, 4), 1, 1, 0, 20⟩,
    ⟨(2, 0), 1, 0, 0, 0⟩,
    ⟨(4, 16), 1, 1, 0, 40⟩,
    ⟨(8, 14), 1, 1, 0, 60⟩],
   [⟨(4, 4), 0, 20, 7, 160⟩,
    ⟨(4, 14), 0, 20, 7, 160⟩,
    ⟨(6, 26), 0, 20, 5, 160⟩],
   [⟨(6, 0), 0, 4, 2, 50⟩,
    ⟨(6, 10), 0, 4, 0, 50⟩,
    ⟨(8, 46), 0, 4, 1, 120⟩],
   [⟨(0, 2), 0, 24, 23, 800⟩,
    ⟨(2, 6), 0, 24, 23, 800⟩,
    ⟨(2, 24), 0, 24, 23, 800⟩],
   [⟨(0, 2), 0, 6, 4, 100⟩,
    ⟨(2, 6), 0, 6, 4, 190⟩,
    ⟨(2, 24), 0, 6, 4, 190⟩],
   [⟨(6, 32), 0, 20, 10, 80⟩,
    ⟨(8, 10), 0, 20, 17, 80⟩,
    ⟨(8, 32), 0, 20, 13, 80⟩],
   [⟨(6, 2), 0, 4, 3, 40⟩,
    ⟨(8, 2), 0, 2, 1, 20⟩,
    ⟨(8, 6), 0, 4, 3, 40⟩],
   [⟨(6, 2), 0, 24, 10, 100⟩,
    ⟨(8, 2), 0, 24, 7, 100⟩,
    ⟨(8, 6), 0, 24, 5, 100⟩],
   [⟨(2, 4), 0, 6, 3, 40⟩,
    ⟨(6, 2), 0, 6, 2, 40⟩,
    ⟨(8, 4), 0, 6, 1, 40⟩],
   [⟨(4, 18), 1, 1, 0, 40⟩,
    ⟨(6, 12), 1, 1, 0, 50⟩,
    ⟨(6, 28), 1, 1, 0, 80⟩],
   [⟨(2, 2), 0, 20, 7, 160⟩,
    ⟨(8, 18), 0, 20, 3, 160⟩,
    ⟨(8, 38), 0, 20, 2, 160⟩],
   [⟨(0, 14), 0, 4, 3, 80⟩,
    ⟨(4, 10), 0, 4, 2, 80⟩,
    ⟨(8, 10), 0, 4, 2, 80⟩],
   [⟨(0, 4), 0, 24, 23, 800⟩,
    ⟨(6, 28), 0, 24, 23, 800⟩,
    ⟨(8, 14), 0, 24, 23, 800⟩],
   [⟨(0, 4), 0, 6, 4, 100⟩,
    ⟨(6, 28), 0, 6, 5, 280⟩,
    ⟨(8, 14), 0, 6, 5, 280⟩],
   [⟨(6, 18), 0, 4, 0, 20⟩,
    ⟨(6, 30), 0, 20, 9, 80⟩,
    ⟨(8, 4), 0, 4, 3, 20⟩],
   [⟨(4, 0), 0, 4, 3, 40⟩,
    ⟨(8, 4), 0, 4, 3, 40⟩],
   [⟨(4, 0), 0, 24, 9, 100⟩,
    ⟨(8, 4), 0, 24, 6, 100⟩],
   [⟨(6, 8), 0, 6, 1, 40⟩,
    ⟨(8, 6), 0, 6, 1, 40⟩],
   [⟨(2, 24), 1, 1, 0, 40⟩,
    ⟨(8, 22), 1, 1, 0, 70⟩],
   [⟨(2, 2), 0, 20, 7, 160⟩,
    ⟨(4, 14), 0, 20, 7, 160⟩],
   [⟨(6, 10), 0, 4, 0, 30⟩,
    ⟨(8, 10), 0, 4, 2, 100⟩],
   [⟨(0, 22), 0, 24, 23, 800⟩,
    ⟨(6, 8), 0, 24, 23, 800⟩],
   [⟨(0, 22), 0, 6, 4, 100⟩,
    ⟨(6, 8), 0, 6, 1, 100⟩],
   [⟨(2, 34), 0, 20, 10, 80⟩,
    ⟨(8, 30), 0, 20, 9, 80⟩],
   [⟨(2, 0), 0, 4, 3, 20⟩,
    ⟨(6, 4), 0, 2, 1, 20⟩],
   [⟨(2, 0), 0, 24, 10, 100⟩,
    ⟨(6, 4), 0, 24, 8, 100⟩],
   [⟨(4, 8), 0, 6, 1, 40⟩,
    ⟨(8, 0), 0, 6, 5, 80⟩],
   [⟨(4, 16), 1, 1, 0, 40⟩,
    ⟨(8, 0), 1, 0, 0, 0⟩],
   [⟨(6, 26), 0, 20, 5, 160⟩],
   [⟨(8, 46), 0, 4, 3, 160⟩],
   [⟨(8, 26), 0, 24, 23, 800⟩],
   [⟨(8, 26), 0, 6, 2, 190⟩],
   [⟨(2, 34), 0, 20, 10, 80⟩],
   [⟨(6, 4), 0, 2, 1, 20⟩],
   [⟨(6, 4), 0, 24, 8, 100⟩],
   [⟨(8, 0), 0, 6, 5, 80⟩],
   [⟨(8, 0), 1, 0, 0, 0⟩]]

private theorem accepted : valid 2 (10 ^ 10) witness = true := by decide +kernel

private theorem complete : covers (witness.headD []) = true := by decide +kernel

/-- Seidov's conjecture for all natural initial terms, with no bound on their size. -/
theorem eventual_constancy (hf : Follows f) : Settles f :=
  certificate_sound accepted complete hf

end DigitProduct
