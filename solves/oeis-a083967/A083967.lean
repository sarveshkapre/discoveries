import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.ModEq

/-!
# Counting digit strings admitting a cut of equal weight (OEIS A083967)

The test is existential. A run of zeros can allow several cuts of one string.
Reflecting the suffix at any such cut produces the same code word.
-/

namespace BalancedDigits

variable {b n : ℕ}

abbrev Word (b : ℕ) := List (Fin b)

def Leading (w : Word b) : Prop := ∃ d t, w = d :: t ∧ 0 < d.val

def weight (w : Word b) : ℕ := (w.map Fin.val).sum

/-- A proper cut into two consecutive blocks of equal digit sum. -/
def Balanced (w : Word b) : Prop :=
  ∃ l r : Word b, w = l ++ r ∧ l ≠ [] ∧ r ≠ [] ∧ weight l = weight r

abbrev Tickets (b k : ℕ) :=
  {w : Word b // w.length = k ∧ Leading w ∧ Balanced w}

private def flipDigit (d : Fin b) : Fin b :=
  if h : d.val = 0 then d else ⟨b - d.val, by omega⟩

private def reflect (w : Word b) : Word b := w.map flipDigit

private def support (w : Word b) := (w.filter (fun d => d.val ≠ 0)).length

@[simp] private lemma weight_nil : weight ([] : Word b) = 0 := rfl

@[simp] private lemma weight_cons (d : Fin b) (w : Word b) :
    weight (d :: w) = d.val + weight w := by simp [weight]

@[simp] private lemma weight_append (u v : Word b) :
    weight (u ++ v) = weight u + weight v := by simp [weight]

@[simp] private lemma support_append (u v : Word b) :
    support (u ++ v) = support u + support v := by simp [support]

@[simp] private lemma reflect_append (u v : Word b) :
    reflect (u ++ v) = reflect u ++ reflect v := by simp [reflect]

@[simp] private lemma reflect_length (w : Word b) :
    (reflect w).length = w.length := by simp [reflect]

@[simp] private lemma reflect_twice (w : Word b) : reflect (reflect w) = w := by
  have hi (d : Fin b) : flipDigit (flipDigit d) = d := by
    apply Fin.ext
    by_cases h : d.val = 0
    · simp [flipDigit, h]
    · simp [flipDigit, h, show b - d.val ≠ 0 by omega, Nat.sub_sub_self d.isLt.le]
  simp [reflect, Function.comp_def, hi]

private lemma weight_pair (w : Word b) :
    weight w + weight (reflect w) = b * support w := by
  induction w with
  | nil => simp [support, reflect]
  | cons d t ih =>
    change d.val + weight t + ((flipDigit d).val + weight (reflect t)) = _
    by_cases hd : d.val = 0
    · simpa [flipDigit, hd, support] using ih
    · have hs : support (d :: t) = support t + 1 := by simp [support, hd]
      rw [hs, Nat.mul_add, Nat.mul_one]
      simp only [flipDigit, dif_neg hd]
      omega

private lemma weight_positive {w : Word b} (hw : Leading w) : 0 < weight w := by
  obtain ⟨d, t, rfl, h⟩ := hw
  rw [weight_cons]
  omega

private lemma leading_prefix {l r s : Word b} (h : Leading (l ++ r)) (hl : l ≠ []) :
    Leading (l ++ s) := by
  cases l with
  | nil => contradiction
  | cons d t => simpa [Leading] using h

/-- Moving a cut over zeros leaves the code unchanged in either direction. -/
private lemma reflect_zeros {w : Word b} (h : weight w = 0 ∨ support w = 0) :
    reflect w = w := by
  induction w with
  | nil => rfl
  | cons d t ih =>
    by_cases hd : d.val = 0
    · have ht : weight t = 0 ∨ support t = 0 := by simpa [hd, support] using h
      change flipDigit d :: reflect t = _
      simp [ih ht, flipDigit, hd]
    · have hs : support (d :: t) = support t + 1 := by simp [support, hd]
      rw [hs, weight_cons] at h
      omega

private lemma unambiguous {l r u v : Word b} (hw : l ++ r = u ++ v)
    (hs : weight r = weight v ∨ support r = support v) :
    l ++ reflect r = u ++ reflect v := by
  rcases List.append_eq_append_iff.mp hw with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ <;>
    simp only [weight_append, support_append] at hs <;>
    rw [reflect_append, reflect_zeros (w := t) (by omega), List.append_assoc]

private lemma split_support (w : Word b) (k : ℕ) (hk : k ≤ support w) :
    ∃ l r : Word b, w = l ++ r ∧ support r = k := by
  induction w with
  | nil => exact ⟨[], [], rfl, (Nat.eq_zero_of_le_zero hk).symm⟩
  | cons d t ih =>
    by_cases h : k ≤ support t
    · obtain ⟨l, r, rfl, hr⟩ := ih h
      exact ⟨d :: l, r, rfl, hr⟩
    · have ht : support (d :: t) ≤ support t + 1 := by
        by_cases hd : d.val = 0 <;> simp [support, hd]
      exact ⟨[], d :: t, rfl, by omega⟩

private abbrev Codes (b k : ℕ) :=
  {w : Word b // w.length = k ∧ Leading w ∧ b ∣ weight w}

/-- After reflection the total sum records the number of nonzero suffix digits. -/
private def Encodes (x y : Word b) : Prop :=
  ∃ l r : Word b, x = l ++ r ∧ y = l ++ reflect r ∧ weight l = weight r

private lemma deterministic {x y z : Word b} (h : Encodes x y) (h' : Encodes x z) :
    y = z := by
  obtain ⟨l, r, rfl, rfl, he⟩ := h
  obtain ⟨u, v, hx, rfl, hf⟩ := h'
  have hw := congrArg weight hx
  simp only [weight_append] at hw
  exact unambiguous hx (.inl (by omega))

private lemma reversible (hb : 1 < b) {x y z : Word b} (h : Encodes x z)
    (h' : Encodes y z) : x = y := by
  obtain ⟨l, r, rfl, rfl, he⟩ := h
  obtain ⟨u, v, rfl, hz, hf⟩ := h'
  have hw := congrArg weight hz
  simp only [weight_append, he, hf] at hw
  have hs : support (reflect r) = support (reflect v) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b)
    rw [← weight_pair, ← weight_pair, reflect_twice, reflect_twice]
    omega
  simpa using unambiguous hz (.inr hs)

private lemma encode (x : Tickets b n) : ∃ y : Codes b n, Encodes x.val y.val := by
  rcases x with ⟨_, hn, hd, l, r, rfl, hl, _, he⟩
  refine ⟨⟨l ++ reflect r, ?_, leading_prefix hd hl, ?_⟩, l, r, rfl, rfl, he⟩
  · simpa using hn
  · exact ⟨support r, by rw [weight_append, he, weight_pair]⟩

private lemma decode (hb : 1 < b) (y : Codes b n) : ∃ x : Tickets b n, Encodes x.val y.val := by
  rcases y with ⟨w, hn, hd, k, hk⟩
  have hs : k ≤ support w := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
    rw [← weight_pair, ← hk]
    omega
  obtain ⟨l, r, rfl, hr⟩ := split_support w k hs
  rw [weight_append, ← hr, ← weight_pair] at hk
  have he : weight l = weight (reflect r) := by omega
  have hl : l ≠ [] := by
    rintro rfl
    obtain ⟨d, t, rfl, h⟩ : Leading r := hd
    have : 0 < (flipDigit d).val := by simp [flipDigit, h.ne']
    change 0 = (flipDigit d).val + weight (reflect t) at he
    omega
  have hpos : 0 < weight l := by
    apply weight_positive
    simpa using (leading_prefix (s := []) hd hl)
  have hne : reflect r ≠ [] := by
    intro h
    rw [h, weight_nil] at he
    omega
  refine ⟨⟨l ++ reflect r, ?_, leading_prefix hd hl, l, reflect r, rfl, hl, hne, he⟩,
    l, reflect r, rfl, by simp, he⟩
  simpa using hn

private noncomputable def encoding (hb : 1 < b) : Tickets b n ≃ Codes b n := by
  choose f hf using (encode (b := b) (n := n))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    exact reversible hb (hf x) (h.symm ▸ hf y : Encodes y.val (f x).val)
  · intro y
    obtain ⟨x, hx⟩ := decode hb y
    exact ⟨x, Subtype.ext (deterministic (hf x) hx)⟩


private def checkDigit (hb : 1 < b) (s : ℕ) : Fin b :=
  flipDigit ⟨s % b, Nat.mod_lt _ (by omega)⟩

private lemma check_spec (hb : 1 < b) (s : ℕ) : b ∣ s + (checkDigit hb s).val := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod, Nat.mod_eq_of_lt (checkDigit hb s).isLt]
  by_cases h : s % b = 0
  · simp [checkDigit, flipDigit, h]
  · have hs := Nat.mod_lt s (show 0 < b by omega)
    simp [checkDigit, flipDigit, h, Nat.add_sub_of_le hs.le]

private lemma check_unique (hb : 1 < b) {s : ℕ} {d : Fin b} (h : b ∣ s + d.val) :
    checkDigit hb s = d := by
  have he : s + (checkDigit hb s).val ≡ s + d.val [MOD b] :=
    (Nat.mod_eq_zero_of_dvd (check_spec hb s)).trans (Nat.mod_eq_zero_of_dvd h).symm
  apply Fin.ext
  exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he).eq_of_lt_of_lt
    (checkDigit hb s).isLt d.isLt

private abbrev Inputs (b n : ℕ) := Fin (b - 1) × (Fin n → Fin b)

private def initial (p : Inputs b n) : Word b :=
  ⟨p.1.val + 1, by omega⟩ :: List.ofFn p.2

private lemma initial_surj {w : Word b} (hn : w.length = n + 1) (hd : Leading w) :
    ∃ p : Inputs b n, initial p = w := by
  obtain ⟨d, t, rfl, h⟩ := hd
  have ht : t.length = n := by simpa using hn
  subst n
  refine ⟨(⟨d.val - 1, by omega⟩, t.get), ?_⟩
  simp [initial, List.ofFn_get, Nat.sub_add_cancel h]

private def complete (hb : 1 < b) (p : Inputs b n) : Codes b (n + 2) :=
  ⟨initial p ++ [checkDigit hb (weight (initial p))], by simp [initial],
    by simp [initial, Leading], by simpa using check_spec hb (weight (initial p))⟩

private noncomputable def completion (hb : 1 < b) : Inputs b n ≃ Codes b (n + 2) := by
  apply Equiv.ofBijective (complete hb)
  constructor
  · intro p q h
    have he : initial p = initial q :=
      List.append_inj_left (congrArg Subtype.val h) (by simp [initial])
    simp only [initial, List.cons.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff] at he
    exact Prod.ext (Fin.ext he.1) (List.ofFn_injective he.2)
  · rintro ⟨w, hn, hd, hs⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨t, d, rfl⟩
    · simp at hn
    rw [List.concat_eq_append] at *
    have ht : t.length = n + 1 := by simpa using hn
    have ht' : Leading t := by
      simpa using (leading_prefix (s := []) hd (by intro he; simp [he] at ht))
    obtain ⟨p, rfl⟩ := initial_surj ht ht'
    refine ⟨p, Subtype.ext ?_⟩
    change initial p ++ [checkDigit hb (weight (initial p))] = (initial p).concat d
    rw [List.concat_eq_append, check_unique hb (d := d) (by simpa using hs)]

/-- A fraction 1/b of all (n+2)-digit base-b words admits at least one balanced cut. -/
theorem general (hb : 1 < b) (n : ℕ) :
    Nat.card (Tickets b (n + 2)) = (b - 1) * b ^ n := by
  rw [Nat.card_congr ((encoding hb).trans (completion hb).symm),
    Nat.card_eq_fintype_card]
  simp [Inputs]

/-- Spezia's count for A083967, indexed from two digits. -/
theorem decimal (n : ℕ) : Nat.card (Tickets 10 (n + 2)) = 9 * 10 ^ n :=
  general (by decide : 1 < 10) n


end BalancedDigits
