import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Nth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A fixed point beyond the double-bitters in OEIS A329101

Match numbers by their ranks in digit-count classes. Evaluate the
entire rank distribution below a 61-digit witness as a single natural
number, in a radix too large to allow carries between coefficients.
-/

namespace Quaternary

open Finset

def weight (d n : ℕ) : ℕ := (Nat.digits 4 n).count d

def rank (d k n : ℕ) := Nat.count (fun x => weight d x = k) n

theorem digit {d : ℕ} (hd : d ≠ 0) (n r : ℕ) (hr : r < 4) :
    weight d (4 * n + r) = weight d n + if r = d then 1 else 0 := by
  by_cases h : r ≠ 0 ∨ n ≠ 0
  · rw [weight, Nat.add_comm, Nat.digits_add 4 (by decide) r n hr h, List.count_cons]
    simp [weight]
  · push Not at h
    simp [h.1, h.2, Ne.symm hd]

private theorem unbounded {d : ℕ} (hd : d ≠ 0) (ht : d < 4) (k : ℕ) :
    (Set.ofPred (fun x => weight d x = k)).Infinite := by
  have seed : ∃ n : ℕ, 0 < n ∧ weight d n = k := by
    induction k with
    | zero =>
      refine ⟨if d = 1 then 2 else 1, by split <;> decide, ?_⟩
      interval_cases d <;> first | contradiction | decide
    | succ k ih =>
      obtain ⟨n, hn, he⟩ := ih
      exact ⟨4 * n + d, by omega, by rw [digit hd _ _ ht, if_pos rfl, he]⟩
  obtain ⟨n, hn, he⟩ := seed
  apply Set.infinite_of_forall_exists_gt
  intro a
  induction a with
  | zero => exact ⟨n, he, hn⟩
  | succ a ih =>
    obtain ⟨m, hm, ham⟩ := ih
    refine ⟨4 * m, ?_, by omega⟩
    change weight d (4 * m) = k
    simpa [Ne.symm hd] using (digit hd m 0 (by decide)).trans
      (by rw [show weight d m = k from hm, if_neg (Ne.symm hd), add_zero] : _ = k)

/-- Pair the ith member of a 1-count class with the ith member of its
2-count counterpart. Ranks start at zero. -/
noncomputable def term (n : ℕ) : ℕ :=
  Nat.nth (fun x => weight 2 x = weight 1 n) (rank 1 (weight 1 n) n)

def Admissible (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ ∀ n, weight 2 (f n) = weight 1 n

theorem matched (n : ℕ) : weight 2 (term n) = weight 1 n :=
  Nat.nth_mem_of_infinite (unbounded (by decide : 2 ≠ 0) (by decide) _) _

theorem same_rank (n : ℕ) : rank 2 (weight 1 n) (term n) = rank 1 (weight 1 n) n :=
  Nat.count_nth_of_infinite (unbounded (by decide : 2 ≠ 0) (by decide) _) _

theorem admissible : Admissible term := by
  refine ⟨?_, matched⟩
  intro n m he
  have hw := (matched n).symm.trans ((congrArg (weight 2) he).trans (matched m))
  have e := same_rank n
  rw [hw, he, same_rank] at e
  exact Nat.count_injective (p := fun x => weight 1 x = weight 1 m) hw rfl e.symm

theorem fixed_iff (n : ℕ) :
    term n = n ↔ weight 2 n = weight 1 n ∧
    rank 2 (weight 1 n) n = rank 1 (weight 1 n) n := by
  constructor
  · intro h
    exact ⟨by simpa [h] using matched n, by simpa [h] using same_rank n⟩
  · rintro ⟨hw, hr⟩
    unfold term
    rw [← hr]
    exact Nat.nth_count hw

/-- Term is lexicographically first among all injective solutions. -/
theorem earliest (f : ℕ → ℕ) (hf : Admissible f) (n : ℕ)
    (h : ∀ i < n, f i = term i) : term n ≤ f n := by
  by_contra! e
  let k := weight 1 n
  let u := rank 2 k (f n)
  have hu : Nat.nth (fun x => weight 2 x = k) u = f n := Nat.nth_count (hf.2 n)
  have h2 := unbounded (by decide : 2 ≠ 0) (by decide) k
  have lt : u < rank 1 k n := (Nat.nth_lt_nth h2).mp (by rw [hu]; exact e)
  let i := Nat.nth (fun x => weight 1 x = k) u
  have h1 := unbounded (by decide : 1 ≠ 0) (by decide) k
  have hi : i < n := Nat.nth_lt_of_lt_count (p := fun x => weight 1 x = k) lt
  have hw : weight 1 i = k := Nat.nth_mem_of_infinite h1 u
  have he : rank 1 k i = u := Nat.count_nth_of_infinite h1 u
  have eq : f i = f n := by rw [h _ hi, term, hw, he, hu]
  exact hi.ne (hf.1 eq)

def packed (d B n : ℕ) := ∑ x ∈ range n, B ^ weight d x

private theorem next (d B n : ℕ) :
    packed d B (n + 1) = packed d B n + B ^ weight d n := sum_range_succ _ n

theorem block (d B n : ℕ) (hd : d = 1 ∨ d = 2) :
    packed d B (4 * n) = (B + 3) * packed d B n := by
  induction n with
  | zero => simp [packed]
  | succ n ih =>
    have h : d ≠ 0 := by omega
    rw [Nat.mul_succ]
    rw [next, next, next, next, ih, next]
    have h0 : weight d (4 * n) = weight d n := by
      simpa [Ne.symm h] using digit h n 0 (by decide)
    rw [h0, digit h n 1 (by decide), digit h n 2 (by decide), digit h n 3 (by decide)]
    rcases hd with rfl | rfl <;> norm_num [pow_succ] <;> ring

private def tailWeight (d B r : ℕ) :=
  if r = 0 then 0 else if r = 1 then 1 else if r = 2 then
    (if d = 1 then 1 + B else 2) else 2 + B

theorem partial_block (d B n r : ℕ) (hd : d = 1 ∨ d = 2) (hr : r < 4) :
    packed d B (4 * n + r) =
      (B + 3) * packed d B n + tailWeight d B r * B ^ weight d n := by
  have h : d ≠ 0 := by omega
  have h0 : weight d (4 * n) = weight d n := by
    simpa [Ne.symm h] using digit h n 0 (by decide)
  have h1 := digit h n 1 (by decide)
  have h2 := digit h n 2 (by decide)
  have e := block d B n hd
  interval_cases r
  · simpa [tailWeight] using e
  · rw [next, h0, e]
    simp [tailWeight]
  · rw [next, next, h0, h1, e]
    rcases hd with rfl | rfl <;> norm_num [tailWeight, pow_succ] <;> ring
  · rw [next, next, next, h0, h1, h2, e]
    rcases hd with rfl | rfl <;> norm_num [tailWeight, pow_succ] <;> ring


private theorem split_packed (d B n k : ℕ) (hB : 0 < B) :
    ∃ lo hi : ℕ, lo ≤ n * B ^ k ∧
      packed d B n = lo + B ^ (k + 1) * (rank d (k + 1) n + B * hi) := by
  induction n with
  | zero => exact ⟨0, 0, by simp [packed, rank]⟩
  | succ n ih =>
    obtain ⟨lo, hi, hlo, e⟩ := ih
    rw [next, e]
    unfold rank
    rw [Nat.count_succ]
    rcases lt_trichotomy (weight d n) (k + 1) with a | a | a
    · refine ⟨lo + B ^ weight d n, hi, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hlo (Nat.pow_le_pow_right hB (by omega))
      · rw [if_neg a.ne]
        ring
    · refine ⟨lo, hi, hlo.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
      rw [if_pos a, a]
      ring
    · obtain ⟨t, et⟩ := Nat.exists_eq_add_of_le (show k + 1 + 1 ≤ weight d n from a)
      refine ⟨lo, hi + B ^ t, hlo.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
      rw [if_neg a.ne', et, pow_add, pow_succ]
      ring

theorem extract (d B n k : ℕ) (h : n < B) :
    packed d B n / B ^ (k + 1) % B = rank d (k + 1) n := by
  have hb : 0 < B := by omega
  obtain ⟨lo, hi, hlo, e⟩ := split_packed d B n k hb
  have hlow : lo < B ^ (k + 1) := by
    rw [pow_succ, mul_comm]
    exact hlo.trans_lt (Nat.mul_lt_mul_of_pos_right h (by positivity))
  have hmid : rank d (k + 1) n < B :=
    (Nat.count_le (fun i => weight d i = k + 1)).trans_lt h
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid]

/-- Read a least-significant-first digit list by first processing its tail. -/
private def fold (d B : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | r :: xs =>
    let v := fold d B xs
    (v.1 + if r = d then 1 else 0, (B + 3) * v.2 + tailWeight d B r * B ^ v.1)

private theorem fold_spec (d B : ℕ) (hd : d = 1 ∨ d = 2) (xs : List ℕ)
    (h : ∀ r ∈ xs, r < 4) :
    fold d B xs = (weight d (Nat.ofDigits 4 xs), packed d B (Nat.ofDigits 4 xs)) := by
  induction xs with
  | nil => simp [fold, packed, weight]
  | cons r xs ih =>
    have hr := h r (by simp)
    rw [fold, ih (fun t ht => h t (by simp [ht])), Nat.ofDigits_cons, Nat.add_comm r,
      digit (by omega : d ≠ 0) _ _ hr, partial_block d B _ r hd hr]


def witness : ℕ := 1669362045421948007169401533036994982
def position : ℕ := 197326667237445787348230920048687417

private def digits : List ℕ :=
  [2, 1, 2, 2, 1, 0, 2, 2, 3, 3, 0, 1, 2, 0, 0, 0, 1, 0, 2, 1, 0,
   2, 1, 3, 2, 0, 0, 0, 3, 2, 0, 0, 0, 1, 3, 3, 2, 1, 2, 3, 0, 2,
   0, 3, 0, 1, 0, 1, 3, 1, 2, 3, 1, 0, 0, 2, 1, 0, 0, 1, 1]

private def base : ℕ := 4 ^ 61

private def certificate (d : ℕ) :=
  let z := fold d base digits
  (z.1, z.2 / base ^ 15 % base)

private theorem certificate_spec (d : ℕ) (hd : d = 1 ∨ d = 2) :
    certificate d = (weight d witness, rank d 15 witness) := by
  unfold certificate
  rw [fold_spec d base hd _ (by decide), show Nat.ofDigits 4 digits = witness by decide]
  have e := extract d base witness 14 (by decide)
  rw [show 14 + 1 = 15 by decide] at e
  dsimp only
  rw [e]

theorem ranks (d : ℕ) (hd : d = 1 ∨ d = 2) :
    weight d witness = 15 ∧ rank d 15 witness = position := by
  have h : certificate d = (15, position) := by
    rcases hd with rfl | rfl <;> decide +kernel
  rwa [certificate_spec d hd, Prod.mk.injEq] at h

theorem witness_fixed : term witness = witness := by
  obtain ⟨a, b⟩ := ranks 1 (by decide)
  obtain ⟨c, d⟩ := ranks 2 (by decide)
  rw [fixed_iff, a, c, d, b]
  exact ⟨rfl, rfl⟩


private theorem leading_three (d m n : ℕ) (hd : d = 1 ∨ d = 2) (hn : n < 4 ^ m) :
    weight d (4 ^ m * 3 + n) = weight d n := by
  have e := (Nat.digits_length_le_iff (by decide : 1 < 4) n).mpr hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e
  unfold weight
  rw [Nat.add_comm, hk, ← Nat.digits_append_zeroes_append_digits (by decide) (by decide),
    List.count_append, List.count_append, List.count_replicate]
  rcases hd with rfl | rfl <;> simp

private theorem full (B m : ℕ) :
    packed 1 B (4 ^ m * 3) = packed 2 B (4 ^ m * 3) := by
  induction m with
  | zero =>
    have a := partial_block 1 B 0 3 (by decide) (by decide)
    have b := partial_block 2 B 0 3 (by decide) (by decide)
    simpa [tailWeight, packed, weight] using a.trans (by
      simpa [tailWeight, packed, weight] using b.symm)
  | succ m ih =>
    rw [pow_succ', mul_assoc, block _ _ _ (by decide), block 2 _ _ (by decide), ih]

private theorem translate (d m n : ℕ) (hd : d = 1 ∨ d = 2) (hn : n < 4 ^ m) :
    rank d 15 (4 ^ m * 3 + n) = rank d 15 (4 ^ m * 3) + rank d 15 n := by
  unfold rank
  rw [Nat.count_add, Nat.count_eq_card_filter_range (fun i => weight d (4 ^ m * 3 + i) = 15),
    Nat.count_eq_card_filter_range (fun i => weight d i = 15) n]
  congr 2
  ext i
  by_cases e : i < n
  · simp [e, leading_three d m i hd (e.trans hn)]
  · simp [e]

/-- Base-four strings on 0 and 3, the double-bitters of A001196. -/
def doubleBitter (n : ℕ) : Prop := ∀ d ∈ Nat.digits 4 n, d = 0 ∨ d = 3

private theorem outside (n : ℕ) (h : weight 1 n = 15) : ¬ doubleBitter n := by
  intro he
  have a : 1 ∉ Nat.digits 4 n := by
    intro e
    have := he 1 e
    omega
  have b : weight 1 n = 0 := List.count_eq_zero.mpr a
  omega

theorem counterexample : term witness = witness ∧ ¬ doubleBitter witness :=
  ⟨witness_fixed, outside witness (ranks 1 (by decide)).1⟩

theorem family (m : ℕ) (hm : 61 ≤ m) :
    let x := 4 ^ m * 3 + witness
    term x = x ∧ ¬ doubleBitter x := by
  have h : witness < 4 ^ m :=
    lt_of_lt_of_le (by decide : witness < 4 ^ 61) (Nat.pow_le_pow_right (by decide) hm)
  have a : weight 1 (4 ^ m * 3 + witness) = 15 :=
    (leading_three 1 m _ (by decide) h).trans (ranks 1 (by decide)).1
  refine ⟨(fixed_iff _).mpr ?_, outside _ a⟩
  rw [a, leading_three _ m _ (by decide) h, (ranks 2 (by decide)).1,
    translate _ m _ (by decide) h, translate 1 m _ (by decide) h,
    (ranks 1 (by decide)).2, (ranks 2 (by decide)).2]
  have e (d : ℕ) := extract d (4 ^ m * 3 + 1) (4 ^ m * 3) 14 (Nat.lt_succ_self _)
  have he : rank 1 15 (4 ^ m * 3) = rank 2 15 (4 ^ m * 3) := by
    rw [← e 1, ← e 2, full]
  simp [he]

theorem infinitely_many :
    {n : ℕ | term n = n ∧ ¬ doubleBitter n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  have h : M < 4 ^ (M + 61) :=
    (Nat.lt_two_pow_self (n := M)).trans_le
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨_, family (M + 61) (by omega), by omega⟩


private theorem zero_rank (d n : ℕ) : rank d 0 n = packed d 0 n := by
  rw [rank, Nat.count_eq_card_filter_range, packed]
  have h (x : ℕ) : (0 : ℕ) ^ weight d x = if weight d x = 0 then 1 else 0 := by
    split
    · rename_i e
      rw [e, pow_zero]
    · rename_i e
      exact zero_pow e
  simp_rw [h]
  simp only [sum_boole, Nat.cast_id]

private theorem neutral (xs : List ℕ) (h : ∀ r ∈ xs, r = 0 ∨ r = 3) :
    fold 1 0 xs = fold 2 0 xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rw [fold, fold, ih (fun t ht => h t (by simp [ht]))]
    rcases h r (by simp) with rfl | rfl <;> simp [tailWeight]

/-- The proposed family is contained strictly in the fixed set. -/
theorem included (n : ℕ) (h : doubleBitter n) : term n = n := by
  have a : weight 1 n = 0 := List.count_eq_zero.mpr (by
    intro e
    have := h 1 e
    omega)
  have b : weight 2 n = 0 := List.count_eq_zero.mpr (by
    intro e
    have := h 2 e
    omega)
  have hl : ∀ r ∈ Nat.digits 4 n, r < 4 := by
    intro r hr
    have := h _ hr
    omega
  have e := neutral _ h
  rw [fold_spec 1 0 (by decide) _ hl, fold_spec 2 0 (by decide) _ hl, Nat.ofDigits_digits] at e
  rw [fixed_iff, a, b, zero_rank, zero_rank]
  exact ⟨rfl, (congrArg Prod.snd e).symm⟩

end Quaternary
