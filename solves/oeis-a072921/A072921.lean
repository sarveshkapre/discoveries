import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean digits and the growth of A072921

For the cumulative digit-sum recurrence, slopes are strictly increasing
integers. We count exceptional slopes by rational approximation. On a
short window with a nonexceptional slope, count hits of each digit in
two layers: corrected multiples of its modulus, then indices inside a
single fibre. Edge digits can be discarded with an explicit error.
-/

noncomputable section

namespace DigitAcceleration

open Finset Filter Topology

/-! ## Two elementary counting estimates -/

/-- Count integral labels from a bound on their span. -/
private lemma pack {α : Type*} (s : Finset α) (f : α → ℤ)
    {D scale : ℝ} (hD : 0 ≤ D) (hl : 0 < scale)
    (span : ∀ i ∈ s, ∀ j ∈ s, scale * ((f i : ℝ) - f j) ≤ D) :
    ((s.image f).card : ℝ) ≤ D / scale + 1 := by
  rcases (s.image f).eq_empty_or_nonempty with emp | hs
  · rw [emp, card_empty, Nat.cast_zero]
    positivity
  let t := s.image f
  let a := t.min' hs
  let b := t.max' hs
  have sub : t ⊆ Icc a b := fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩
  have ha : a ∈ t := min'_mem _ _
  have hb : b ∈ t := max'_mem _ _
  have ab : a ≤ b := (mem_Icc.mp (sub ha)).2
  have hbnd : (t.card : ℤ) ≤ b + 1 - a := by
    rw [← Int.card_Icc_of_le a b (by omega : a ≤ b + 1)]
    exact_mod_cast card_le_card sub
  have hc : (t.card : ℝ) ≤ b + 1 - (a : ℝ) := by exact_mod_cast hbnd
  obtain ⟨i, hi, ei⟩ := mem_image.mp hb
  obtain ⟨j, hj, ej⟩ := mem_image.mp ha
  have h := span i hi j hj
  rw [ei, ej, mul_comm] at h
  have hd := (le_div_iff₀ hl).mpr h
  change (t.card : ℝ) ≤ _
  linarith

private lemma fibres {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (B : ℝ) (hf : ∀ b, ((s.filter fun i => f i = b).card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ (s.image f).card * B := by
  have e := card_eq_sum_card_fiberwise (s := s) (t := s.image f) (f := f)
    (fun i hi => mem_image_of_mem f hi)
  rw [e, Nat.cast_sum]
  simpa using sum_le_sum (s := s.image f) fun b _ => hf b

/-- A small denominator with small absolute residual. -/
private lemma approx (v M : ℝ) (m : 0 < M) {K : ℕ} (k : 0 < K) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ p : ℤ, |q * v - p * M| ≤ M / K := by
  obtain ⟨p, l, hl, ul, h⟩ := Real.exists_int_int_abs_mul_sub_le (v / M) k
  refine ⟨l.toNat, by omega, by omega, p, ?_⟩
  have el : (l.toNat : ℝ) = l := by exact_mod_cast Int.toNat_of_nonneg hl.le
  rw [el, show (l : ℝ) * v - p * M = (l * (v / M) - p) * M by field_simp, abs_mul, abs_of_pos m]
  have hk : (0 : ℝ) < K := by positivity
  calc
    _ ≤ (1 / (K + 1)) * M := mul_le_mul_of_nonneg_right h m.le
    _ ≤ M / K := by field_simp; linarith

/-! ## A digit in a nearly linear window -/

def digit (w x : ℕ) := (x / w) % 10

private def level (w x : ℕ) : ℤ := ↑(x / (10 * w))

lemma band {w x : ℕ} (hw : 0 < w) :
    (digit w x : ℝ) * w ≤ x - (10 * (w : ℝ)) * level w x ∧
    (x : ℝ) - (10 * (w : ℝ)) * level w x ≤ digit w x * (w : ℝ) + w := by
  have ex : x = (x / (10 * w)) * (10 * w) + digit w x * w + x % w := by
    have h := Nat.div_add_mod (x / w) 10
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm w 10] at h
    have e := Nat.div_add_mod x w
    unfold digit
    nlinarith [congrArg (fun u => w * u) h]
  have r : x % w < w := Nat.mod_lt x hw
  have eq : (x : ℝ) = (level w x : ℝ) * (10 * w) + (digit w x : ℝ) * w + ↑(x % w) := by
    simp only [level, Int.cast_natCast]
    exact_mod_cast ex
  have hr : (x % w : ℕ) < (w : ℝ) := by exact_mod_cast r
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x % w)]

private def block (q i : ℕ) : ℤ := ↑(i / q)

private lemma residue {q i j : ℕ} (same : i % q = j % q) :
    (i : ℝ) - j = q * ((block q i : ℝ) - block q j) := by
  have h : i + q * (j / q) = j + q * (i / q) := by
    have := Nat.div_add_mod i q
    have := Nat.div_add_mod j q
    omega
  have e : (i : ℝ) + q * (block q j : ℝ) = j + q * (block q i : ℝ) := by
    simp only [block, Int.cast_natCast]
    exact_mod_cast h
  linarith

/-- Count indices confined to one residue and one digit band. The integer-valued
map f records the quotient after subtracting the rational part of the drift. -/
private lemma strip {s : Finset ℕ} {q H : ℕ} (hq : 0 < q) (f : ℕ → ℤ)
    {M R c : ℝ} (m : 0 < M) (r : 0 < |R|) (hc : 0 ≤ c)
    (top : ∀ i ∈ s, i < H)
    (same : ∀ i ∈ s, ∀ j ∈ s, i % q = j % q)
    (err : ∀ i ∈ s, ∀ j ∈ s,
      |M * ((f i : ℝ) - f j) - R * ((block q i : ℝ) - block q j)| ≤ c) :
    (s.card : ℝ) ≤ ((|R| * (H / (q : ℝ)) + c) / M + 1) * (c / |R| + 1) := by
  have qpos : (0 : ℝ) < q := by positivity
  have outer : ((s.image f).card : ℝ) ≤ (|R| * (H / (q : ℝ)) + c) / M + 1 := by
    apply pack _ _ (by positivity) m
    intro i hi j hj
    have iz : (i : ℝ) ≤ H := by exact_mod_cast (top i hi).le
    have jz : (j : ℝ) ≤ H := by exact_mod_cast (top j hj).le
    have gap : |(block q i : ℝ) - block q j| ≤ H / (q : ℝ) := by
      apply (le_div_iff₀ qpos).mpr
      rw [mul_comm, ← abs_of_pos qpos, ← abs_mul, ← residue (same i hi j hj)]
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],
        by linarith [Nat.cast_nonneg (α := ℝ) j]⟩
    have e := (abs_le.mp (err i hi j hj)).2
    have t := mul_le_mul_of_nonneg_left gap (abs_nonneg R)
    rw [← abs_mul] at t
    linarith [(abs_le.mp t).2]
  refine (fibres s f (c / |R| + 1) ?_).trans (mul_le_mul_of_nonneg_right outer (by positivity))
  intro b
  let u := s.filter fun i => f i = b
  have inj : Set.InjOn (block q) u := by
    intro i hi j hj e
    have sh := same i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    have eq := residue sh
    rw [e, sub_self, mul_zero] at eq
    exact_mod_cast sub_eq_zero.mp eq
  change (u.card : ℝ) ≤ _
  rw [← card_image_of_injOn inj]
  apply pack _ _ hc r
  intro i hi j hj
  obtain ⟨si, ei⟩ := mem_filter.mp hi
  obtain ⟨sj, ej⟩ := mem_filter.mp hj
  have t := err i si j sj
  rw [ei, ej, sub_self, mul_zero, zero_sub, abs_neg, abs_mul] at t
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) r.le).trans t

private def hits (a : ℕ → ℕ) (H w d : ℕ) := (range H).filter fun i => digit w (a i) = d

private lemma window {a : ℕ → ℕ} {H w q : ℕ} {v A E : ℝ}
    (flat : ∀ i < H, A + i * v ≤ a i ∧ (a i : ℝ) ≤ A + i * v + E)
    (hw : 0 < w) (he : 0 ≤ E) (hq : 0 < q) (p : ℤ) (d : ℕ)
    (r : 0 < |(q : ℝ) * v - p * (10 * w)|) :
    let D := |(q : ℝ) * v - p * (10 * w)|
    ((hits a H w d).card : ℝ) ≤
      q * ((D * (H / (q : ℝ)) + (E + w)) / (10 * w) + 1) * ((E + w) / D + 1) := by
  let t := hits a H w d
  let M : ℝ := 10 * w
  let R : ℝ := q * v - p * M
  let f := fun i => level w (a i) - p * block q i
  have rem (i : ℕ) (hi : i ∈ t) :
      -(d : ℝ) * w - w ≤ M * level w (a i) - A - i * v ∧
      M * level w (a i) - A - i * v ≤ E - d * w := by
    obtain ⟨lt, eq⟩ := mem_filter.mp hi
    have b := band (x := a i) hw
    rw [eq] at b
    unfold M
    constructor <;> linarith [flat i (mem_range.mp lt)]
  have card : ((t.image (fun i => i % q)).card : ℝ) ≤ q := by
    have sub : t.image (fun i => i % q) ⊆ range q := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt j hq)
    exact_mod_cast (card_le_card sub).trans_eq (card_range q)
  dsimp only
  rw [mul_assoc (q : ℝ)]
  refine (fibres t (fun i => i % q) _ ?_).trans (mul_le_mul_of_nonneg_right card (by positivity))
  intro z
  have pair : ∀ i ∈ t.filter (fun i => i % q = z), ∀ j ∈ t.filter (fun i => i % q = z),
      i % q = j % q := fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  apply strip hq f (M := M) (R := R) (by unfold M; positivity) r (by positivity)
    (fun _ hi => mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1) pair
  intro i hi j hj
  have ri := rem i (mem_filter.mp hi).1
  have rj := rem j (mem_filter.mp hj).1
  have e := congrArg (fun x : ℝ => x * v) (residue (pair i hi j hj))
  simp only [f, Int.cast_sub, Int.cast_mul, R]
  apply abs_le.mpr
  constructor <;> linarith


/-! ## Choosing the window and bounding near-rational slopes -/

/-- The discarded places are those too close to the low or high end.
In the interior, H is of order √M/K. -/
structure Interior (N H K M : ℝ) : Prop where
  k : 10 ≤ K
  h : 0 < H
  m : 0 < M
  low : K ^ 6 ≤ H
  high : K ^ 6 * H ≤ N
  small : K ^ 2 * H ^ 2 ≤ M
  large : M ≤ 10 * K ^ 2 * H ^ 2

namespace Interior

variable {N H K M D q : ℝ}

private lemma square (s : Interior N H K M) : K ^ 2 ≤ H :=
  (pow_le_pow_right₀ (by linarith [s.k] : 1 ≤ K) (by decide : 2 ≤ 6)).trans s.low

private lemma threshold (s : Interior N H K M) :
    1 ≤ K ^ 2 * M / H ∧ K ^ 2 * M / H ≤ M := by
  have hk : 1 ≤ K ^ 2 := one_le_pow₀ (by linarith [s.k])
  have hh := hk.trans s.square
  have hm : H ≤ M := calc
    _ ≤ H ^ 2 := by nlinarith
    _ ≤ K ^ 2 * H ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hk
    _ ≤ _ := s.small
  rw [le_div_iff₀ s.h, div_le_iff₀ s.h]
  constructor
  · simpa using hm.trans (le_mul_of_one_le_left s.m.le hk)
  · rw [mul_comm M]
    exact mul_le_mul_of_nonneg_right s.square s.m.le

/-- Substitute the chosen scales into the two-fibre bound. -/
private lemma local_bound (s : Interior N H K M) (q1 : q ≤ K) (qp : 0 < q)
    (good : K ^ 2 * M / H ≤ D) (near : D ≤ M / K) :
    let c := K * H ^ 2 + M / 10
    q * ((D * (H / q) + c) / M + 1) * (c / D + 1) ≤ H * (1 / 10 + 8 / K) := by
  let c := K * H ^ 2 + M / 10
  have k : 0 < K := by linarith [s.k]
  have m := s.m
  have h := s.h
  have d : 0 < D := by linarith [s.threshold.1]
  have pos : 0 ≤ c := by unfold c; positivity
  have cm : c / M ≤ 1 / 10 + 1 / K := by
    unfold c
    field_simp
    linarith [s.small]
  have co : c / M ≤ 1 := by
    have : 1 / K ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) s.k
    linarith
  have cl := (div_le_iff₀ m).mp co
  have cd : c / D ≤ H / K ^ 2 := by
    rw [div_le_div_iff₀ d (by positivity)]
    rw [div_le_iff₀ h] at good
    nlinarith [mul_le_mul_of_nonneg_right cl (sq_nonneg K)]
  have dc : D / M ≤ 1 / K := by
    field_simp at near ⊢
    linarith
  have one : 1 ≤ H / K ^ 2 := by rw [le_div_iff₀ (by positivity)]; simpa using s.square
  have rem : q * (c / M + 1) * (c / D + 1) ≤ K * 2 * (2 * (H / K ^ 2)) :=
    mul_le_mul (mul_le_mul q1 (by linarith) (by positivity) k.le) (by linarith)
      (by positivity) (by positivity)
  have eq : K * 2 * (2 * (H / K ^ 2)) = H * (4 / K) := by field_simp; norm_num
  rw [eq] at rem
  change q * ((D * (H / q) + c) / M + 1) * (c / D + 1) ≤ _
  calc
    _ = H * (c / M + D / M) + q * (c / M + 1) * (c / D + 1) := by field_simp; ring
    _ ≤ H * ((1 / 10 + 1 / K) + 1 / K) + H * (4 / K) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add cm dc) h.le) rem
    _ ≤ _ := by field_simp; linarith

private lemma rare_bound (s : Interior N H K M) :
    let T := K ^ 2 * M / H
    K * ((K * (K * N) + 2 * T) / M + 1) * (2 * T + 1) ≤ 93 * N / K := by
  let T := K ^ 2 * M / H
  have k : 0 < K := by linarith [s.k]
  have m := s.m
  have h := s.h
  have n : 0 < N := lt_of_lt_of_le (by positivity) s.high
  have t : 1 ≤ T := s.threshold.1
  have u : T ≤ M := s.threshold.2
  have p : 0 < T := by linarith
  have a : (K * (K * N) + 2 * T) / M + 1 ≤ K ^ 2 * N / M + 3 := by
    field_simp
    linarith
  have main : K ^ 5 * N / H ≤ N / K := by
    field_simp
    linarith [s.low]
  have edge : K ^ 3 * M / H ≤ 10 * N / K := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left s.large (show 0 ≤ K ^ 4 by positivity),
      mul_le_mul_of_nonneg_right s.high h.le]
  calc
    _ ≤ K * (K ^ 2 * N / M + 3) * (3 * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a k.le) (by change 2 * T + 1 ≤ _; linarith)
        (by positivity) (by positivity)
    _ = 3 * (K ^ 5 * N / H) + 9 * (K ^ 3 * M / H) := by unfold T; field_simp; ring
    _ ≤ _ := by rw [mul_div_assoc 10] at edge; rw [mul_div_assoc 93]; linarith

end Interior


/-- Distinct integer slopes make the union of the near-rational exceptions small. -/
private lemma exceptional {N H K : ℕ} {M : ℝ} (s : Interior N H K M)
    (v q : ℕ → ℕ) (p : ℕ → ℤ)
    (inj : Function.Injective v)
    (top : ∀ n < N, (v n : ℝ) ≤ K * (N : ℝ))
    (pos : ∀ n, 0 < q n) (small : ∀ n, q n ≤ K) :
    let T := (K : ℝ) ^ 2 * M / H
    (((range N).filter fun n => |(q n : ℝ) * v n - p n * M| < T).card : ℝ) ≤ 93 * N / K := by
  let T := (K : ℝ) ^ 2 * M / H
  let u := (range N).filter fun n => |(q n : ℝ) * v n - p n * M| < T
  let B := ((K : ℝ) * (K * (N : ℝ)) + 2 * T) / M + 1
  have m := s.m
  have t : 0 < T := by have z : 1 ≤ T := s.threshold.1; linarith
  have bound (i : ℕ) (hi : i ∈ u) :
      -T ≤ (p i : ℝ) * M ∧ (p i : ℝ) * M ≤ K * (K * (N : ℝ)) + T := by
    obtain ⟨lt, near⟩ := mem_filter.mp hi
    have a : (q i : ℝ) * v i ≤ (K : ℝ) * (K * (N : ℝ)) :=
      mul_le_mul (by exact_mod_cast small i) (top i (mem_range.mp lt)) (by positivity) (by positivity)
    constructor <;> linarith [abs_lt.mp near, show 0 ≤ (q i : ℝ) * v i by positivity]
  have num : ((u.image p).card : ℝ) ≤ B := by
    apply pack _ _ (by positivity) m
    intro i hi j hj
    linarith [bound i hi, bound j hj]
  change (u.card : ℝ) ≤ _
  apply le_trans _ s.rare_bound
  change _ ≤ (K : ℝ) * B * (2 * T + 1)
  rw [mul_comm (K : ℝ) B, mul_assoc]
  refine (fibres u p _ ?_).trans (mul_le_mul_of_nonneg_right num (by positivity))
  intro z
  let r := u.filter fun i => p i = z
  have count : ((r.image q).card : ℝ) ≤ K := by
    have sub : r.image q ⊆ Icc 1 K := by
      intro i hi
      obtain ⟨n, _, rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨pos n, small n⟩
    exact_mod_cast (card_le_card sub).trans_eq (by simp [Nat.card_Icc] : (Icc 1 K).card = K)
  refine (fibres r q _ ?_).trans (mul_le_mul_of_nonneg_right count (by positivity))
  intro y
  let a := r.filter fun i => q i = y
  have span (i : ℕ) (hi : i ∈ a) : |(y : ℝ) * v i - z * M| < T ∧ 0 < y := by
    obtain ⟨hi, hq⟩ := mem_filter.mp hi
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    rw [← hp, ← hq]
    exact ⟨(mem_filter.mp hi).2, pos i⟩
  let g := fun i => (v i : ℤ)
  have gi : Function.Injective g := by
    intro i j e
    apply inj
    unfold g at e
    exact_mod_cast e
  change (a.card : ℝ) ≤ _
  rw [← card_image_of_injective a gi]
  have aux : ((a.image g).card : ℝ) ≤ 2 * T / 1 + 1 := by
    apply pack _ _ (by positivity) (by norm_num)
    intro i hi j hj
    have yi : (1 : ℝ) ≤ y := by exact_mod_cast (span i hi).2
    have high := (abs_lt.mp (span i hi).1).2
    have low := (abs_lt.mp (span j hj).1).1
    simp only [g, Int.cast_natCast]
    by_cases h : v j ≤ v i
    · have h' : (v j : ℝ) ≤ v i := by exact_mod_cast h
      nlinarith
    · have h' : (v i : ℝ) < v j := by exact_mod_cast lt_of_not_ge h
      linarith
  simpa using aux


private lemma slide (a : ℕ → ℕ) (N H w d : ℕ) :
    (H : ℝ) * (hits a N w d).card ≤ H * (H : ℝ) +
      ∑ i ∈ range N, ((hits (fun k => a (i + k)) H w d).card : ℝ) := by
  let f := fun n => if digit w (a n) = d then (1 : ℝ) else 0
  have shift (k : ℕ) (hk : k ∈ range H) :
      (∑ i ∈ range N, f i) ≤ H + ∑ i ∈ range N, f (i + k) := by
    have h₁ : (∑ i ∈ range N, f i) ≤ ∑ i ∈ range (k + N), f i := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro i _ _
      unfold f
      split <;> norm_num
    have h₂ : (∑ i ∈ range k, f i) ≤ (H : ℝ) := by
      have b : (∑ i ∈ range k, f i) ≤ ∑ _ ∈ range k, (1 : ℝ) :=
        sum_le_sum fun _ _ => by unfold f; split <;> norm_num
      exact b.trans (by simpa using (show (k : ℝ) ≤ H by exact_mod_cast (mem_range.mp hk).le))
    rw [sum_range_add] at h₁
    exact h₁.trans (add_le_add h₂ (le_of_eq (sum_congr rfl fun i _ => by rw [add_comm k i])))
  have all := sum_le_sum shift
  rw [sum_const, sum_add_distrib, sum_comm (s := range H) (t := range N)] at all
  simpa [f, sum_boole, hits] using all

/-- One-place upper frequencies. The estimate is uniform in the chosen decimal digit. -/
private theorem frequency {N H K w : ℕ} (s : Interior N H K (10 * (w : ℝ)))
    (a v : ℕ → ℕ) (inj : Function.Injective v)
    (top : ∀ n < N, (v n : ℝ) ≤ K * (N : ℝ))
    (flat : ∀ n < N, ∀ i < H,
      (a n : ℝ) + i * (v n : ℝ) ≤ a (n + i) ∧
      (a (n + i) : ℝ) ≤ a n + i * (v n : ℝ) + K * (H : ℝ) ^ 2) (d : ℕ) :
    ((hits a N w d).card : ℝ) ≤ N * (1 / 10 + 102 / (K : ℝ)) := by
  let M : ℝ := 10 * w
  let T := (K : ℝ) ^ 2 * M / H
  have m : 0 < M := s.m
  have k : 0 < K := by exact_mod_cast (by linarith [s.k] : 0 < (K : ℝ))
  have hw : 0 < w := by exact_mod_cast (by linarith [s.m] : 0 < (w : ℝ))
  choose q qp qs p near using fun n => approx (v n) M m k
  let bad := fun n => |(q n : ℝ) * v n - p n * M| < T
  let base := (H : ℝ) * (1 / 10 + 8 / (K : ℝ))
  have h (n : ℕ) (hn : n ∈ range N) :
      ((hits (fun i => a (n + i)) H w d).card : ℝ) ≤
        base + (if bad n then 1 else 0) * H := by
    split
    · have cnt : (hits (fun i => a (n + i)) H w d).card ≤ H :=
        (card_filter_le _ _).trans_eq (card_range _)
      rw [one_mul]
      exact (show ((hits (fun i => a (n + i)) H w d).card : ℝ) ≤ H by exact_mod_cast cnt).trans
        (le_add_of_nonneg_left (by unfold base; positivity))
    · rename_i good
      have g : T ≤ |(q n : ℝ) * v n - p n * M| := le_of_not_gt good
      have r : 0 < |(q n : ℝ) * v n - p n * M| :=
        lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one s.threshold.1) g
      rw [zero_mul, add_zero]
      apply (window (a := fun i => a (n + i)) (flat n (mem_range.mp hn)) hw
        (by positivity) (qp n) (p n) d r).trans
      have bnd := s.local_bound (q := q n) (by exact_mod_cast qs n)
        (by exact_mod_cast qp n) g (near n)
      dsimp only at bnd
      rw [show 10 * (w : ℝ) / 10 = w by ring] at bnd
      exact bnd
  have agg := sum_le_sum h
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, sum_boole] at agg
  have cnt : (((range N).filter bad).card : ℝ) ≤ 93 * N / K :=
    exceptional s v q p inj top qp qs
  have edge : (H : ℝ) ≤ N / (K : ℝ) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith [s.k])
      (by decide : (6 : ℕ) ≠ 0)) s.h.le) s.high
  apply le_of_mul_le_mul_left _ s.h
  apply (slide a N H w d).trans
  calc
    _ ≤ (N / (K : ℝ)) * H + (N * base + (93 * N / K) * H) :=
      add_le_add (mul_le_mul_of_nonneg_right edge s.h.le)
        (agg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right cnt s.h.le)))
    _ = _ := by unfold base; ring


lemma digit_bound (w n : ℕ) : digit w n < 10 := Nat.mod_lt _ (by decide)

/-- Upper estimates for both weights j and 9-j give the two sides of a mean estimate. -/
private lemma weight {a : ℕ → ℕ} {N w : ℕ} {B : ℝ}
    (bound : ∀ d, ((hits a N w d).card : ℝ) ≤ B)
    (f : ℕ → ℝ) (pos : ∀ d < 10, 0 ≤ f d) (mass : ∑ d ∈ range 10, f d = 45) :
    ∑ i ∈ range N, f (digit w (a i)) ≤ 45 * B := by
  have maps : ∀ i ∈ range N, digit w (a i) ∈ range 10 :=
    fun _ _ => mem_range.mpr (digit_bound _ _)
  rw [← sum_fiberwise_of_maps_to maps, ← mass, sum_mul]
  apply sum_le_sum
  intro d hd
  calc
    _ = ∑ _i ∈ (hits a N w d), f d := by
      exact sum_congr rfl fun _ hi => congrArg f (mem_filter.mp hi).2
    _ = f d * ((hits a N w d).card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound d) (pos d (mem_range.mp hd))

private lemma one_digit {a : ℕ → ℕ} {N w K : ℕ}
    (bound : ∀ d, ((hits a N w d).card : ℝ) ≤ N * (1 / 10 + 102 / (K : ℝ))) :
    |(∑ i ∈ range N, (digit w (a i) : ℝ)) - 9 / 2 * N| ≤ 4590 * N / K := by
  have h₁ := weight bound (fun d => (d : ℝ)) (by intros; positivity)
    (by norm_num [sum_range_succ])
  have h₂ := weight bound (fun d => 9 - (d : ℝ))
    (fun d hd => sub_nonneg.mpr (by exact_mod_cast (show d ≤ 9 by omega)))
    (by norm_num [sum_range_succ])
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h₂
  have val : 45 * ((N : ℝ) * (1 / 10 + 102 / (K : ℝ))) = 9 / 2 * N + 4590 * N / K := by ring
  rw [val] at h₁ h₂
  apply abs_le.mpr
  constructor <;> linarith


/-! ## The recurrence and its elementary size bounds -/

def sod (n : ℕ) := (Nat.digits 10 n).sum

lemma split_digit (n : ℕ) : sod n = n % 10 + sod (n / 10) := by
  by_cases h : n = 0
  · simp [h, sod]
  · unfold sod
    rw [Nat.digits_of_two_le_of_pos (by decide) (Nat.pos_of_ne_zero h), List.sum_cons]

lemma sod_pos {n : ℕ} (hn : 0 < n) : 0 < sod n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [split_digit]
    by_cases small : n < 10
    · rw [Nat.mod_eq_of_lt small]
      omega
    · have := ih (n / 10) (by omega) (by omega)
      omega

lemma sod_expand {n j : ℕ} (small : n < 10 ^ j) :
    sod n = ∑ i ∈ range j, digit (10 ^ i) n := by
  induction j generalizing n with
  | zero =>
    have : n = 0 := by simpa using small
    simp [this, sod]
  | succ j ih =>
    rw [split_digit, sum_range_succ', ih (n := n / 10) (by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact small)]
    simp only [digit, pow_zero, Nat.div_one, Nat.div_div_eq_div_mul, pow_succ']
    exact add_comm _ _

lemma sod_bound {n j : ℕ} (small : n < 10 ^ j) : sod n ≤ 9 * j := by
  rw [sod_expand small, mul_comm]
  simpa using sum_le_sum (s := range j)
    (fun i _ => Nat.le_of_lt_succ (digit_bound (10 ^ i) n))

/-- At time i the pair is (a(i+1), sum of the first i digit sums). -/
def state : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | i + 1 =>
    let (x, v) := state i
    let u := v + sod x
    (x + u, u)

def a (i : ℕ) := (state i).1
def speed (i : ℕ) := (state i).2
def slope (i : ℕ) := speed (i + 1)

@[simp] lemma a_zero : a 0 = 1 := rfl
@[simp] lemma speed_zero : speed 0 = 0 := rfl
lemma step (i : ℕ) : a (i + 1) = a i + speed (i + 1) := rfl
lemma accel (i : ℕ) : speed (i + 1) = speed i + sod (a i) := rfl

lemma a_pos (i : ℕ) : 0 < a i := by
  induction i with
  | zero => decide
  | succ i ih => rw [step]; omega

theorem cumulative (n : ℕ) : speed n = ∑ i ∈ range n, sod (a i) := by
  induction n with
  | zero => simp
  | succ i ih => rw [accel, ih, sum_range_succ]

theorem source (i : ℕ) : a (i + 1) = a i + ∑ j ∈ range (i + 1), sod (a j) := by
  rw [step, cumulative]

lemma increasing : StrictMono speed :=
  strictMono_nat_of_lt_succ fun n => by rw [accel]; exact Nat.lt_add_of_pos_right (sod_pos (a_pos n))

def len (n : ℕ) := Nat.log 10 n + 1
def guardDigits (n : ℕ) := len (len n) + 2
def factor (n : ℕ) := 10 ^ guardDigits n
def places (n : ℕ) := 2 * len n + 2 * guardDigits n

lemma len_upper (n : ℕ) : n < 10 ^ len n := Nat.lt_pow_succ_log_self (by decide) _
lemma len_pos (n : ℕ) : 0 < len n := Nat.succ_pos _
lemma guard_pos (n : ℕ) : 0 < guardDigits n := Nat.succ_pos _

lemma scales (n : ℕ) : 100 * len n ≤ factor n ∧ 9 * places n ≤ factor n := by
  have h : 100 * len n ≤ factor n := by
    unfold factor guardDigits
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_right _ (len_upper _).le
  have l : guardDigits n ≤ len n + 3 := by
    change Nat.log 10 (len n) + 1 + 2 ≤ _
    have := Nat.log_le_self 10 (len n)
    omega
  have := len_pos n
  unfold places
  omega

lemma big (n : ℕ) : 100 ≤ factor n := by
  have := (scales n).1
  have := len_pos n
  omega


variable {N i j : ℕ}

private lemma room (hi : i ≤ 2 * N) :
    1 + factor N * i ^ 2 < 10 ^ places N := by
  have m := len_upper N
  have k := big N
  have h : i ≤ 2 * 10 ^ len N := by omega
  calc
    _ ≤ 1 + factor N * (2 * 10 ^ len N) ^ 2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) _
    _ < (10 ^ len N) ^ 2 * factor N ^ 2 := by
      have a : 0 < (10 ^ len N) ^ 2 := by positivity
      have b : 4 * factor N + 2 ≤ factor N ^ 2 := by nlinarith
      nlinarith only [a, Nat.mul_le_mul_left ((10 ^ len N) ^ 2) b]
    _ = _ := by
      unfold places factor
      rw [pow_add, Nat.mul_comm 2 (len N), Nat.mul_comm 2 (guardDigits N), pow_mul, pow_mul]

lemma bounds (hi : i ≤ 2 * N) :
    a i ≤ 1 + factor N * i ^ 2 ∧ speed i ≤ factor N * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨u, v⟩ := ih (by omega)
    have w := (sod_bound (u.trans_lt (room (N := N) (by omega)))).trans (scales N).2
    have h : speed (i + 1) ≤ factor N * (i + 1) := by
      rw [accel, Nat.mul_succ]
      omega
    exact ⟨by rw [step]; nlinarith, h⟩

lemma small_terms (hi : i ≤ 2 * N) : a i < 10 ^ places N :=
  (bounds hi).1.trans_lt (room hi)

private lemma variation (h : i + j ≤ 2 * N) :
    speed (i + j) ≤ speed i + factor N * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, accel, Nat.mul_succ]
    have v := ih (by omega)
    have w := (sod_bound (small_terms (N := N) (i := i + j) (by omega))).trans (scales N).2
    omega

private lemma tangent (h : i + j ≤ 2 * N) :
    a i + j * slope i ≤ a (i + j) ∧
    a (i + j) ≤ a i + j * slope i + factor N * j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨lo, hi⟩ := ih (by omega)
    have v := variation (i := i + 1) (j := j) (N := N) (by omega)
    have l := increasing.monotone (show i + 1 ≤ i + j + 1 by omega)
    rw [show i + 1 + j = i + j + 1 by omega] at v
    unfold slope at *
    rw [← Nat.add_assoc, step]
    constructor <;> nlinarith

/-- The middle places can all be treated at the same accuracy. -/
private lemma choose_window (hn : 0 < N)
    (lo : 16 * guardDigits N ≤ j) (hi : j + 16 * guardDigits N < places N) :
    ∃ H : ℕ, H ≤ N ∧ Interior N H (factor N) (10 * (↑(10 ^ j : ℕ) : ℝ)) := by
  let r := guardDigits N
  let e := (j + 1) / 2 - r
  have rp : 0 < r := guard_pos N
  have low : 6 * r ≤ e := by unfold e r; omega
  have high : r * 6 + e ≤ Nat.log 10 N := by
    unfold places len at hi
    change j + 16 * guardDigits N < 2 * (Nat.log 10 N + 1) + 2 * guardDigits N at hi
    unfold e r
    omega
  have a₁ : r * 2 + e * 2 ≤ j + 1 := by unfold e r; omega
  have a₂ : j + 1 ≤ 1 + r * 2 + e * 2 := by unfold e r; omega
  have h : factor N ^ 6 * 10 ^ e ≤ N := by
    unfold factor
    rw [← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 10) high).trans
      (Nat.pow_log_le_self 10 hn.ne')
  have u : 10 ^ e ≤ N :=
    le_trans (le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by have := big N; omega))) h
  refine ⟨10 ^ e, u, ?_⟩
  constructor
  · exact_mod_cast (show 10 ≤ factor N by have := big N; omega)
  · positivity
  · positivity
  · have b : factor N ^ 6 ≤ 10 ^ e := by
      unfold factor
      rw [← pow_mul, Nat.mul_comm _ 6]
      exact Nat.pow_le_pow_right (by decide) low
    exact_mod_cast b
  · exact_mod_cast h
  · have b : factor N ^ 2 * (10 ^ e) ^ 2 ≤ 10 * 10 ^ j := by
      unfold factor
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) a₁
    exact_mod_cast b
  · have b : 10 * 10 ^ j ≤ 10 * factor N ^ 2 * (10 ^ e) ^ 2 := by
      unfold factor
      rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_succ', ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast b


private def column (N j : ℕ) : ℝ :=
  ∑ i ∈ range N, (digit (10 ^ j) (a i) : ℝ)

theorem middle (hn : 0 < N) (lo : 16 * guardDigits N ≤ j)
    (hi : j + 16 * guardDigits N < places N) :
    |column N j - 9 / 2 * N| ≤ 4590 * N / factor N := by
  obtain ⟨H, lim, s⟩ := choose_window hn lo hi
  apply one_digit
  refine frequency s a slope (increasing.injective.comp Nat.succ_injective) ?_ ?_
  · intro n h
    have b := (bounds (N := N) (i := n + 1) (by omega)).2
    unfold slope
    exact_mod_cast b.trans (Nat.mul_le_mul_left (factor N) (show n + 1 ≤ N by omega))
  · intro n h i hi
    obtain ⟨l, u⟩ := tangent (i := n) (j := i) (N := N) (by omega)
    have w := u.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left (factor N) (Nat.pow_le_pow_left hi.le 2)) _)
    exact ⟨by exact_mod_cast l, by exact_mod_cast w⟩

private lemma trivial_column (N j : ℕ) : |column N j - 9 / 2 * N| ≤ 9 * N := by
  have l : 0 ≤ column N j := by unfold column; positivity
  have u : column N j ≤ 9 * N := by
    have h : column N j ≤ ∑ _ ∈ range N, (9 : ℝ) := by
      apply sum_le_sum
      intro i _
      exact_mod_cast Nat.le_of_lt_succ (digit_bound _ _)
    simpa [mul_comm] using h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def margins (N : ℕ) :=
  range (16 * guardDigits N) ∪ Ico (places N - 16 * guardDigits N) (places N)

private lemma margins_size (N : ℕ) : (margins N).card ≤ 32 * guardDigits N := by
  apply (card_union_le _ _).trans
  rw [card_range, Nat.card_Ico]
  omega

private lemma columns_sum (N : ℕ) :
    ∑ j ∈ range (places N), column N j = speed N := by
  unfold column
  rw [sum_comm, cumulative, Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [sod_expand (small_terms (N := N) (i := i) (by omega)), Nat.cast_sum]

private lemma total_error (hn : 0 < N) :
    |(speed N : ℝ) - (places N : ℝ) * (9 / 2 * N)| ≤
      (places N : ℝ) * (4590 * N / factor N) + 32 * guardDigits N * (9 * N : ℝ) := by
  let u := range (places N)
  let err := fun j => |column N j - 9 / 2 * N|
  let cost := 4590 * (N : ℝ) / factor N
  have b (j : ℕ) (hj : j ∈ u) :
      err j ≤ cost + (if j ∈ margins N then 1 else 0) * (9 * (N : ℝ)) := by
    split
    · rw [one_mul]
      exact (trivial_column N j).trans (le_add_of_nonneg_left (by unfold cost; positivity))
    · rename_i away
      have h := mem_range.mp hj
      simp only [margins, mem_union, mem_range, mem_Ico] at away
      rw [zero_mul, add_zero]
      exact middle hn (by omega) (by omega)
  have bound := sum_le_sum b
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole] at bound
  have small : ((u.filter fun j => j ∈ margins N).card : ℝ) ≤ 32 * guardDigits N := by
    exact_mod_cast (card_le_card (show u.filter (fun j => j ∈ margins N) ⊆ margins N from
      fun _ hj => (mem_filter.mp hj).2)).trans (margins_size N)
  have ct : u.card = places N := card_range _
  rw [ct] at bound
  have eq : (speed N : ℝ) - (places N : ℝ) * (9 / 2 * N) =
      ∑ j ∈ u, (column N j - 9 / 2 * N) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ct]
    exact congrArg (fun x : ℝ => x - (places N : ℝ) * (9 / 2 * N)) (columns_sum N).symm
  rw [eq]
  exact (abs_sum_le_sum_abs _ _).trans (bound.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right small (by positivity))))


/-! ## Summing the velocities and passing to the limit -/

/-- Cumulative digit sum, including all boundary positions. -/
theorem velocity (n : ℕ) :
    |(speed n : ℝ) - 9 * n * len n| ≤ 807 * n * guardDigits n := by
  by_cases h : n = 0
  · simp [h]
  have u : 9 * (places n : ℝ) ≤ factor n := by exact_mod_cast (scales n).2
  have hp : 0 < (factor n : ℝ) := by exact_mod_cast (show 0 < factor n by have := big n; omega)
  have pc : (places n : ℝ) = 2 * len n + 2 * (guardDigits n : ℝ) := by simp [places]
  have a : (places n : ℝ) * (4590 * n / factor n) ≤ 510 * n := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) n)]
  have b : (n : ℝ) ≤ n * (guardDigits n : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast guard_pos n)
  have c := abs_le.mp (total_error (Nat.pos_of_ne_zero h))
  rw [pc] at c a
  apply abs_le.mpr
  constructor <;> nlinarith only [a, b, c, Nat.cast_nonneg (α := ℝ) n]

private lemma length_gap (hi : i ≤ N) : i * len N ≤ i * len i + 10 * N := by
  by_cases zero : i = 0
  · simp [zero]
  let d := len N - len i
  have add : len N = len i + d := by
    have h : len i ≤ len N := Nat.add_le_add_right (Nat.log_monotone hi) 1
    unfold d
    omega
  have diff : i * d ≤ 10 * N := calc
    _ ≤ 10 ^ len i * 10 ^ d := Nat.mul_le_mul (len_upper i).le (Nat.lt_pow_self (by decide)).le
    _ = 10 ^ len N := by rw [← pow_add, ← add]
    _ ≤ _ := by
      rw [len, pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 10 (by omega))
  rw [add, Nat.mul_add]
  omega

private lemma uniform (hi : i ≤ N) :
    |(speed i : ℝ) - 9 * i * len N| ≤ 900 * N * guardDigits N := by
  have l : len i ≤ len N := Nat.add_le_add_right (Nat.log_monotone hi) 1
  have g : guardDigits i ≤ guardDigits N :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.log_monotone l) 1) 2
  have e : (i : ℝ) * guardDigits i ≤ N * (guardDigits N : ℝ) :=
    by exact_mod_cast Nat.mul_le_mul hi g
  have t : (N : ℝ) ≤ N * (guardDigits N : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast guard_pos N)
  have p : (i : ℝ) * len i ≤ i * (len N : ℝ) := by exact_mod_cast Nat.mul_le_mul_left i l
  have q : (i : ℝ) * len N ≤ i * (len i : ℝ) + 10 * N := by exact_mod_cast length_gap hi
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (velocity i), Nat.cast_nonneg (α := ℝ) N]

/-- The indexing of the OEIS entry starts at one. -/
def term (n : ℕ) := a (n - 1)

theorem initial : term 1 = 1 := rfl

theorem recurrence (n : ℕ) :
    term (n + 2) = term (n + 1) + ∑ j ∈ range (n + 1), sod (term (j + 1)) := by
  simpa [term] using source n

lemma sum_speed (hn : 0 < N) : (term N : ℝ) = 1 + ∑ i ∈ range N, (speed i : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simp [h, initial]
    have h' := ih (by omega)
    have next : term (n + 1) = term n + speed n := by
      obtain _ | n := n
      · contradiction
      · simpa [term] using step n
    rw [next, Nat.cast_add, h', sum_range_succ]
    ring

private lemma triangle (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) = (n : ℝ) * (n - (1 : ℝ)) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem discrete_error (hn : 0 < N) :
    |(term N : ℝ) - 9 / 2 * (N : ℝ) ^ 2 * len N| ≤
      910 * (N : ℝ) ^ 2 * guardDigits N := by
  have h := (abs_sum_le_sum_abs (fun i => (speed i : ℝ) - 9 * i * len N) (range N)).trans
    (sum_le_sum fun i hi => uniform (mem_range.mp hi).le)
  rw [sum_const, card_range, nsmul_eq_mul, sum_sub_distrib, ← sum_mul, ← mul_sum, triangle] at h
  have l : (len N : ℝ) ≤ 2 * N := by
    exact_mod_cast (show len N ≤ 2 * N by unfold len; have := Nat.log_le_self 10 N; omega)
  have t : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * guardDigits N :=
    le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast guard_pos N)
  have n : (1 : ℝ) ≤ N := by exact_mod_cast hn
  rw [sum_speed hn]
  apply abs_le.mpr
  constructor <;> nlinarith [abs_le.mp h, show (0 : ℝ) ≤ len N by positivity]


private lemma base_positive : 0 < Real.log 10 := Real.log_pos (by norm_num)

private lemma log_bounds (hn : 0 < N) :
    ((len N : ℝ) - 1) * Real.log 10 ≤ Real.log N ∧ Real.log N ≤ len N * Real.log 10 := by
  have lo : (10 : ℝ) ^ Nat.log 10 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 10 hn.ne'
  have hi : (N : ℝ) ≤ 10 ^ len N := by exact_mod_cast (len_upper N).le
  have a₁ := Real.log_le_log (by positivity) lo
  have a₂ := Real.log_le_log (by positivity) hi
  rw [Real.log_pow] at a₁ a₂
  simpa [len] using And.intro a₁ a₂

/-- An explicit O(n² log log n) error term, rounded out to whole decimal places. -/
theorem estimate (hn : 0 < N) :
    |(term N : ℝ) - 9 / (2 * Real.log 10) * ((N : ℝ) ^ 2 * Real.log N)| ≤
      915 * (N : ℝ) ^ 2 * guardDigits N := by
  have t : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * guardDigits N :=
    le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast guard_pos N)
  have g := base_positive
  have low := (le_div_iff₀ g).mpr (log_bounds hn).1
  have high := (div_le_iff₀ g).mpr (log_bounds hn).2
  have l := mul_le_mul_of_nonneg_left low (sq_nonneg (N : ℝ))
  have h := mul_le_mul_of_nonneg_left high (sq_nonneg (N : ℝ))
  rw [show 9 / (2 * Real.log 10) * ((N : ℝ) ^ 2 * Real.log N) =
      9 / 2 * (N : ℝ) ^ 2 * (Real.log N / Real.log 10) by ring]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (discrete_error hn), sq_nonneg (N : ℝ)]

private lemma guard_squared (n : ℕ) : guardDigits n ^ 2 ≤ 16 * len n := by
  have h (m : ℕ) : (m + 3) ^ 2 ≤ 16 * 10 ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ 10]
      have bound := Nat.pow_le_pow_left (show m + 1 + 3 ≤ 2 * (m + 3) by omega) 2
      rw [mul_pow] at bound
      omega
  exact (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 10 (len_pos n).ne'))

private lemma guard_grows : Tendsto guardDigits atTop atTop := by
  have grow : Tendsto len atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (10 ^ b : ℕ)] with i hi
    have := Nat.le_log_of_pow_le (by decide : 1 < 10) hi
    unfold len
    omega
  refine tendsto_atTop_mono (f := fun n => len (len n)) ?_ (grow.comp grow)
  intro i
  unfold guardDigits
  omega

private lemma relative (hn : 10 ≤ N) :
    |(term N : ℝ) / ((N : ℝ) ^ 2 * Real.log N) - 9 / (2 * Real.log 10)| ≤
      (29280 / Real.log 10) / guardDigits N := by
  have n : (10 : ℝ) ≤ N := by exact_mod_cast hn
  have np : (0 : ℝ) < N := by linarith
  have g : (0 : ℝ) < guardDigits N := by exact_mod_cast guard_pos N
  have b := base_positive
  have l := Real.log_le_log (by norm_num : (0 : ℝ) < 10) n
  have lp : 0 < Real.log N := by linarith
  have sq : (guardDigits N : ℝ) ^ 2 ≤ 16 * len N := by exact_mod_cast guard_squared N
  have err : (guardDigits N : ℝ) ^ 2 * Real.log 10 ≤ 32 * Real.log N := by
    linarith [mul_le_mul_of_nonneg_right sq b.le, (log_bounds (N := N) (by omega)).1]
  have denom : 0 < (N : ℝ) ^ 2 * Real.log N := by positivity
  rw [div_sub' denom.ne', abs_div, abs_of_pos denom,
    mul_comm ((N : ℝ) ^ 2 * Real.log N)]
  apply (div_le_div_of_nonneg_right (estimate (N := N) (by omega)) denom.le).trans
  field_simp
  linarith

/-- Cloitre's proposed scale holds. The logarithm is natural. -/
theorem cloitre :
    Tendsto (fun n : ℕ => (term n : ℝ) / ((n : ℝ) ^ 2 * Real.log n))
      atTop (𝓝 (9 / (2 * Real.log 10))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have grow : Tendsto (fun n => (guardDigits n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp guard_grows
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (grow.const_div_atTop (29280 / Real.log 10)) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (10 : ℕ)] with n hn
  simpa only [Real.norm_eq_abs] using relative hn

end DigitAcceleration
