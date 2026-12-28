import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Fixed points of the least power-chain matching (OEIS A294370)

Root numbers run through the positive nonmultiples of the base in
increasing order. We allow arbitrary integer bases greater than one.
No coprimality is needed.
-/

namespace PowerMatching

/-- The (k+1)st positive number not divisible by b. -/
def root (b k : ℕ) := k + 1 + k / (b - 1)

def encode (b e k : ℕ) := b ^ e * root b k

variable {b n : ℕ}

theorem root_pos (b k : ℕ) : 0 < root b k := by unfold root; positivity

theorem root_strict (b : ℕ) : StrictMono (root b) := by
  intro i j h
  have : i / (b - 1) ≤ j / (b - 1) := Nat.div_le_div_right h.le
  unfold root
  omega

private theorem root_parts (hb : 1 < b) (k : ℕ) :
    root b k = b * (k / (b - 1)) + (k % (b - 1) + 1) ∧ k % (b - 1) + 1 < b := by
  have h := Nat.div_add_mod k (b - 1)
  have ht := Nat.mod_lt k (show 0 < b - 1 by omega)
  have e := Nat.mul_le_mul_right (k / (b - 1)) (show 1 ≤ b by omega)
  rw [one_mul] at e
  rw [Nat.sub_mul, one_mul] at h
  unfold root
  omega

private theorem root_rem (hb : 1 < b) (k : ℕ) : root b k % b ≠ 0 := by
  obtain ⟨h, hr⟩ := root_parts hb k
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  omega

private theorem root_div (hb : 1 < b) (k : ℕ) :
    root b k / b = k / (b - 1) := by
  obtain ⟨h, hr⟩ := root_parts hb k
  rw [h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

private theorem root_exists (hb : 1 < b) (h : n % b ≠ 0) : ∃ k, root b k = n := by
  have hr := Nat.mod_lt n (show 0 < b by omega)
  refine ⟨(b - 1) * (n / b) + (n % b - 1), ?_⟩
  rw [root, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show n % b - 1 < b - 1 by omega),
    add_zero, Nat.sub_mul, one_mul]
  have := Nat.div_add_mod n b
  have e := Nat.mul_le_mul_right (n / b) (show 1 ≤ b by omega)
  rw [one_mul] at e
  omega

theorem encode_pos (hb : 1 < b) (e k : ℕ) : 0 < encode b e k :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (root_pos _ _)

@[simp] theorem encode_zero (b k : ℕ) : encode b 0 k = root b k := by simp [encode]

theorem encode_succ (b e k : ℕ) : encode b (e + 1) k = b * encode b e k := by
  rw [encode, pow_succ', mul_assoc, encode]

theorem decomposition (hb : 1 < b) (hn : 0 < n) : ∃ e k, encode b e k = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n % b = 0
    · have he : b * (n / b) = n := by simpa [h] using Nat.div_add_mod n b
      have hp : 0 < n / b := Nat.pos_of_ne_zero (by
        intro e
        rw [e, mul_zero] at he
        omega)
      obtain ⟨e, k, hk⟩ := ih _ (Nat.div_lt_self hn hb) hp
      exact ⟨e + 1, k, by rw [encode_succ, hk, he]⟩
    · obtain ⟨k, hk⟩ := root_exists hb h
      exact ⟨0, k, by rw [encode_zero, hk]⟩

theorem unique (hb : 1 < b) {e f k l : ℕ} (h : encode b e k = encode b f l) :
    e = f ∧ k = l := by
  induction e generalizing f with
  | zero =>
    cases f with
    | zero => exact ⟨rfl, (root_strict b).injective (by simpa using h)⟩
    | succ f =>
      rw [encode_zero, encode_succ] at h
      exact False.elim (root_rem hb k (by rw [h, Nat.mul_mod_right]))
  | succ e ih =>
    cases f with
    | zero =>
      rw [encode_zero, encode_succ] at h
      exact False.elim (root_rem hb l (by rw [← h, Nat.mul_mod_right]))
    | succ f =>
      rw [encode_succ, encode_succ] at h
      obtain ⟨a, z⟩ := ih (Nat.mul_left_cancel (by omega) h)
      exact ⟨congrArg Nat.succ a, z⟩

/-- Keep the exponent and rank, switching from base i to base j. -/
noncomputable def term (i j n : ℕ) : ℕ :=
  if h : 1 < i ∧ 0 < n then
    let w := decomposition h.1 h.2
    encode j w.choose w.choose_spec.choose
  else 0

variable {i j : ℕ}

theorem term_encode (hi : 1 < i) (j e k : ℕ) :
    term i j (encode i e k) = encode j e k := by
  have h := And.intro hi (encode_pos hi e k)
  rw [term, dif_pos h]
  let w := decomposition h.1 h.2
  obtain ⟨he, hk⟩ := unique hi w.choose_spec.choose_spec
  exact congrArg₂ (encode j) he hk

theorem inverse (hi : 1 < i) (hj : 1 < j) : Function.LeftInverse (term j i) (term i j) := by
  intro n
  by_cases h : n = 0
  · simp [h, term]
  obtain ⟨e, k, rfl⟩ := decomposition hi (Nat.pos_of_ne_zero h)
  rw [term_encode hi, term_encode hj]

/-- Zero is ignored in the original problem. We extend every competitor by zero. -/
def Admissible (i j : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ Function.Injective f ∧ ∀ n > 0, f (i * n) = j * f n

theorem admissible (hi : 1 < i) (hj : 1 < j) : Admissible i j (term i j) := by
  refine ⟨by simp [term], (inverse hi hj).injective, ?_⟩
  intro n hn
  obtain ⟨e, k, rfl⟩ := decomposition hi hn
  rw [← encode_succ, term_encode hi, term_encode hi, encode_succ]

private theorem chain (hi : 1 < i) (f : ℕ → ℕ) (hf : Admissible i j f) (e k : ℕ) :
    f (encode i e k) = j ^ e * f (root i k) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [encode_succ, hf.2.2 _ (encode_pos hi _ _), ih, pow_succ', mul_assoc]

theorem earliest (hi : 1 < i) (hj : 1 < j) (f : ℕ → ℕ) (hf : Admissible i j f)
    (n : ℕ) (hn : 0 < n) (h : ∀ m, 0 < m → m < n → f m = term i j m) :
    term i j n ≤ f n := by
  obtain ⟨e, k, rfl⟩ := decomposition hi hn
  cases e with
  | succ e =>
    have hs : encode i e k < encode i (e + 1) k := by
      rw [encode_succ]
      simpa using Nat.mul_lt_mul_of_pos_right hi (encode_pos hi e k)
    have a := h _ (encode_pos hi _ _) hs
    rw [encode_succ, hf.2.2 _ (encode_pos hi _ _), a, (admissible hi hj).2.2 _ (encode_pos hi _ _)]
  | zero =>
    have hp : 0 < f (encode i 0 k) := by
      apply Nat.pos_of_ne_zero
      exact fun he => hn.ne' (hf.2.1 (he.trans hf.1.symm))
    obtain ⟨e, l, hl⟩ := decomposition hj hp
    rw [term_encode hi, encode_zero, ← hl]
    by_contra! el
    have hlt : l < k := by
      by_contra! hle
      exact el.not_ge ((root_strict j).monotone hle |>.trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))
    have a := h (encode i 0 l) (encode_pos hi _ _) (by
      rw [encode_zero, encode_zero]
      exact root_strict _ hlt)
    rw [term_encode hi, encode_zero, encode_zero] at a
    have b : f (encode i e l) = f (encode i 0 k) := by
      rw [chain hi f hf, a]
      exact hl
    exact hlt.ne (unique hi (hf.2.1 b)).2

/-- Adjacent bases can tie after one multiplication only at rank i.
Here k is the zero-based index, so the rank is k + 1. -/
theorem adjacent (hi : 1 < i) (k : ℕ) :
    i * root i k ≤ (i + 1) * root (i + 1) k ∧
    (i * root i k = (i + 1) * root (i + 1) k ↔ k + 1 = i) := by
  let q := k / i
  let a := k / (i - 1)
  have hq : k < (q + 1) * i := Nat.lt_mul_div_succ k (by omega) |>.trans_eq (mul_comm _ _)
  have e : i = (i - 1) + 1 := by omega
  have ha : i * a ≤ k + a := by
    calc
      i * a = (i - 1) * a + a := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, ← e]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_div_le k (i - 1)) a
  have hu : a ≤ 2 * q + 1 := by
    have h : k < (2 * q + 2) * (i - 1) := by
      apply hq.trans_le
      calc
        _ ≤ (q + 1) * (2 * (i - 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    by_contra! h'
    have p := Nat.mul_le_mul_right (i - 1) (show 2 * q + 2 ≤ a by omega)
    exact h.not_ge (p.trans (Nat.div_mul_le_self k (i - 1)))
  unfold root
  rw [Nat.add_sub_cancel]
  change i * (k + 1 + a) ≤ (i + 1) * (k + 1 + q) ∧
    (i * (k + 1 + a) = (i + 1) * (k + 1 + q) ↔ k + 1 = i)
  have hmul := Nat.mul_le_mul_right q (show 2 ≤ i by omega)
  constructor
  · nlinarith
  constructor
  · intro h
    have q0 : q = 0 := by nlinarith
    have a1 : a = 1 := by
      rw [q0] at hu h
      have : a ≠ 0 := by intro e; rw [e] at h; nlinarith
      exact le_antisymm (by simpa using hu) (Nat.pos_of_ne_zero this)
    rw [a1, q0] at h
    nlinarith
  · intro h
    have q0 : q = 0 := Nat.div_eq_of_lt (by omega)
    have a1 : a = 1 := by
      dsimp [a]
      rw [show i - 1 = k by omega, Nat.div_self (by omega)]
    rw [a1, q0, h]
    ring

private theorem bridge (hi : 1 < i) (hij : i ≤ j) (k : ℕ) :
    i * root i k ≤ j * root j k := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact ih.trans (adjacent (hi.trans_le h) k).1

theorem tie (hi : 1 < i) (hij : i < j) (k : ℕ) :
    i * root i k = j * root j k ↔ j = i + 1 ∧ k + 1 = i := by
  constructor
  · intro h
    have h1 : 1 < i + 1 := by omega
    have e := (adjacent hi k).2.mp (le_antisymm (adjacent hi k).1
      ((bridge h1 hij k).trans h.ge))
    refine ⟨?_, e⟩
    by_contra! hn
    have f : i + 1 + 1 ≤ j := by omega
    have g := (adjacent h1 k).2.mp (le_antisymm (adjacent h1 k).1
      (((bridge (by omega) f k).trans h.ge).trans (adjacent hi k).1))
    omega
  · rintro ⟨rfl, e⟩
    exact (adjacent hi k).2.mpr e

private theorem beyond (hi : 1 < i) (hij : i < j) (e k : ℕ) :
    encode i (e + 2) k < encode j (e + 2) k := by
  have h : i ^ (e + 1) < j ^ (e + 1) := Nat.pow_lt_pow_left hij (by omega)
  rw [encode, encode, pow_succ i (e + 1), pow_succ j (e + 1), mul_assoc, mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (by omega) (root_pos i k))).trans_le
    (Nat.mul_le_mul_left _ (bridge hi hij.le k))

/-- Complete classification in chain coordinates. -/
theorem classify (hi : 1 < i) (hij : i < j) (e k : ℕ) :
    term i j (encode i e k) = encode i e k ↔
      (e = 0 ∧ k / (i - 1) = k / (j - 1)) ∨
      (e = 1 ∧ j = i + 1 ∧ k + 1 = i) := by
  rw [term_encode hi]
  match e with
  | 0 => simp [root, eq_comm]
  | 1 =>
    rw [encode_succ, encode_succ, encode_zero, encode_zero, eq_comm, tie hi hij]
    simp
  | e + 2 =>
    have := beyond hi hij e k
    omega

private theorem special (hi : 1 < i) : encode i 1 (i - 1) = i * (i + 1) := by
  rw [encode, pow_one, root, Nat.div_self (by omega), Nat.sub_add_cancel hi.le]

/-- In terms of the input itself, the exponent-zero condition is that the
integer lies strictly between q*j and (q+1)*i for some q ≥ 0. -/
theorem fixed (hi : 1 < i) (hij : i < j) (hn : 0 < n) :
    term i j n = n ↔
      (n % i ≠ 0 ∧ n % j ≠ 0 ∧ n / i = n / j) ∨ (j = i + 1 ∧ n = i * j) := by
  have hj := hi.trans hij
  constructor
  · obtain ⟨e, k, rfl⟩ := decomposition hi hn
    intro h
    rcases (classify hi hij e k).mp h with ⟨rfl, he⟩ | ⟨rfl, rfl, hk⟩
    · rw [term_encode hi, encode_zero, encode_zero] at h
      rw [encode_zero]
      left
      exact ⟨root_rem hi k, by rw [← h]; exact root_rem hj k,
        by rw [root_div hi, ← h, root_div hj, he]⟩
    · right
      rw [show k = i - 1 by omega]
      exact ⟨rfl, special hi⟩
  · rintro (⟨ai, aj, q⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨k, hk⟩ := root_exists hi ai
      obtain ⟨l, hl⟩ := root_exists hj aj
      have a := root_div hi k
      have b := root_div hj l
      rw [hk] at a
      rw [hl] at b
      have : k = l := by unfold root at hk hl; omega
      subst l
      rw [← hk, ← encode_zero i k, term_encode hi, encode_zero, encode_zero, hk, hl]
    · rw [← special hi]
      exact (classify hi hij _ _).mpr (Or.inr ⟨rfl, rfl, by omega⟩)

theorem sigrist (n : ℕ) (hn : 0 < n) : term 2 3 n = n ↔ n = 1 ∨ n = 6 := by
  rw [fixed (by decide : 1 < 2) (by decide : 2 < 3) hn]
  omega

end PowerMatching
