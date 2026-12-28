import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Long repunits containing all nonzero digits

A277059, Andrei Zabolotskii and Altug Alkan. The two outside blocks
of digits of the product are related by ordinary subtraction with
borrows. All digit lists in the proof are most significant first.
-/

namespace RepunitCover

abbrev Pairs := List (ℕ × ℕ)
variable {n r c a b d i j k L : ℕ} {p : Pairs}

/-- Repunits, with the empty one included for induction. -/
def rep (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => n ^ l + rep n l

private theorem rep_step (n l : ℕ) : rep n (l + 1) = rep n l * n + 1 := by
  induction l with
  | zero => simp [rep]
  | succ l ih =>
    rw [rep, rep, pow_succ]
    rw [rep] at ih
    linear_combination ih

theorem rep_id (hn : 2 ≤ n) (l : ℕ) : (n - 1) * rep n l + 1 = n ^ l := by
  induction l with
  | zero => simp [rep]
  | succ l ih =>
    rw [rep, mul_add, add_assoc, ih, pow_succ]
    nlinarith [congrArg (fun t => t * n ^ l) (Nat.sub_add_cancel (by omega : 1 ≤ n))]

/-- An occurrence at a base-n position. We only ask about positive digits. -/
def Shows (n x d : ℕ) : Prop := ∃ i : ℕ, x / n ^ i % n = d

def Works (n k : ℕ) : Prop :=
  ∃ l₀, ∀ l ≥ l₀, ∀ d, 0 < d → d < n → Shows n (k * rep n l) d

def Least (n k : ℕ) : Prop := Works n k ∧ ∀ j, Works n j → k ≤ j

private def read (n : ℕ) : Pairs → ℕ
  | [] => 0
  | (a, _) :: p => a * n ^ p.length + read n p

private def other (n : ℕ) : Pairs → ℕ
  | [] => 0
  | (_, b) :: p => b * n ^ p.length + other n p

private def flat : Pairs → List ℕ
  | [] => []
  | (a, b) :: p => a :: b :: flat p

/-- c is the borrow at the left, d the incoming borrow from the right. -/
private inductive Trace (n r : ℕ) : ℕ → Pairs → Prop
  | nil : Trace n r 0 []
  | cons {a b c d : ℕ} {p : Pairs} (ha : a < n) (hb : b < n) (hc : c ≤ 1)
      (eq : a + b + d = r + n * c) (rest : Trace n r d p) :
      Trace n r c ((a, b) :: p)

private theorem borrow (h : Trace n r c p) : c ≤ 1 := by cases h <;> omega

private theorem size (h : Trace n r c p) :
    read n p < n ^ p.length ∧ other n p < n ^ p.length := by
  induction h with
  | nil => simp [read, other]
  | @cons a b c d p ha hb _ _ _ ih =>
    rw [read, other, List.length_cons, pow_succ]
    constructor <;> nlinarith [Nat.mul_le_mul_left (n ^ p.length) ha,
      Nat.mul_le_mul_left (n ^ p.length) hb]

private theorem arithmetic (h : Trace n r c p) :
    read n p + other n p = r * rep n p.length + c * n ^ p.length := by
  induction h with
  | nil => simp [read, other, rep]
  | @cons a b c d p ha hb hc eq rest ih =>
    rw [read, other, List.length_cons, rep, pow_succ]
    nlinarith [congrArg (fun t => t * n ^ p.length) eq]

private theorem trace_exists (hr : 1 ≤ r) (hrn : r < n) (L q : ℕ)
    (h : q < n ^ L) : ∃ c p, Trace n r c p ∧ p.length = L ∧ read n p = q := by
  induction L generalizing q with
  | zero =>
    simp only [pow_zero] at h
    exact ⟨0, [], .nil, rfl, by rw [read]; omega⟩
  | succ L ih =>
    have hp : 0 < n ^ L := pow_pos (by omega) _
    have ha : q / n ^ L < n := by rw [Nat.div_lt_iff_lt_mul hp, mul_comm, ← pow_succ]; exact h
    obtain ⟨d, p, t, hl, he⟩ := ih _ (Nat.mod_lt q hp)
    have hd := borrow t
    have aux : ∃ c b, b < n ∧ c ≤ 1 ∧ q / n ^ L + b + d = r + n * c := by
      by_cases e : q / n ^ L + d ≤ r
      · exact ⟨0, r - (q / n ^ L + d), lt_of_le_of_lt (Nat.sub_le _ _) hrn,
          by decide, by simp; omega⟩
      · exact ⟨1, r + n - (q / n ^ L + d), by omega, by decide, by simp; omega⟩
    obtain ⟨c, b, hb, hc, eq⟩ := aux
    exact ⟨c, _, .cons ha hb hc eq t, by simp [hl], by
      rw [read, hl, he, Nat.div_add_mod']⟩

private theorem show_one {x : ℕ} (ha : a < n) :
    Shows n (x * n + a) d ↔ a = d ∨ Shows n x d := by
  have lo : (x * n + a) % n = a := by simp [Nat.mod_eq_of_lt ha]
  have hi : (x * n + a) / n = x := by
    rw [mul_comm, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt ha, add_zero]
  have step (i : ℕ) : (x * n + a) / n ^ (i + 1) = x / n ^ i := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hi]
  constructor
  · rintro ⟨(_ | i), h⟩
    · left; simpa [lo] using h
    · exact .inr ⟨i, by rwa [step] at h⟩
  · rintro (rfl | ⟨i, h⟩)
    · exact ⟨0, by simpa using lo⟩
    · exact ⟨i + 1, by rwa [step]⟩

private theorem show_pair (t : Trace n r c p) (x y : ℕ) :
    (Shows n (x * n ^ p.length + read n p) d ∨
      Shows n (y * n ^ p.length + other n p) d) ↔
        d ∈ flat p ∨ Shows n x d ∨ Shows n y d := by
  induction t generalizing x y with
  | nil => simp [flat, read, other]
  | @cons a b c e p ha hb _ _ _ ih =>
    rw [read, other, List.length_cons, pow_succ,
      show x * (n ^ p.length * n) + (a * n ^ p.length + read n p) =
        (x * n + a) * n ^ p.length + read n p by ring,
      show y * (n ^ p.length * n) + (b * n ^ p.length + other n p) =
        (y * n + b) * n ^ p.length + other n p by ring, ih, show_one ha, show_one hb]
    simp only [flat, List.mem_cons, eq_comm (a := d) (b := a), eq_comm (a := d) (b := b)]
    tauto

private theorem show_read (t : Trace n r c p) (x : ℕ) :
    Shows n (x * n ^ p.length + read n p) d → d ∈ flat p ∨ Shows n x d := by
  induction t generalizing x with
  | nil => simp [flat, read]
  | @cons a b c e p ha hb _ _ _ ih =>
    rw [read, List.length_cons, pow_succ,
      show x * (n ^ p.length * n) + (a * n ^ p.length + read n p) =
        (x * n + a) * n ^ p.length + read n p by ring]
    intro h
    rcases ih _ h with h|h
    · exact .inl (by simp [flat, h])
    · rcases (show_one ha).mp h with h|h
      · exact .inl (by simp [flat, h])
      · exact .inr h

private theorem show_prefix (t : Trace n r c p) (y : ℕ) (h : Shows n y d) :
    Shows n (y * n ^ p.length + other n p) d := by
  induction t generalizing y with
  | nil => simpa [other] using h
  | @cons a b c e p ha hb _ _ _ ih =>
    rw [other, List.length_cons, pow_succ,
      show y * (n ^ p.length * n) + (b * n ^ p.length + other n p) =
        (y * n + b) * n ^ p.length + other n p by ring]
    exact ih _ ((show_one hb).mpr (.inr h))

private theorem show_mid (hr : r < n) (x u : ℕ) :
    Shows n (x * n ^ (u + 1) + r * rep n (u + 1)) d ↔ d = r ∨ Shows n x d := by
  induction u with
  | zero =>
    simpa [rep, eq_comm (a := d) (b := r)] using (show_one (d := d) (x := x) hr)
  | succ u ih =>
    rw [pow_succ, rep_step,
      show x * (n ^ (u + 1) * n) + r * (rep n (u + 1) * n + 1) =
        (x * n ^ (u + 1) + r * rep n (u + 1)) * n + r by ring, show_one hr, ih]
    simp [eq_comm (a := d) (b := r)]

private theorem rep_add (n u l : ℕ) : rep n (u + l) = rep n u * n ^ l + rep n l := by
  induction u with
  | zero => simp [rep]
  | succ u ih => rw [Nat.succ_add, rep, ih, pow_add, rep.eq_2 n u]; ring

private def bag (r c : ℕ) (p : Pairs) : List ℕ :=
  flat p ++ if c = 0 then [r] else [r, r - 1]

private def required (n : ℕ) := List.range' 1 (n - 1)

private theorem req : d ∈ required n ↔ 0 < d ∧ d < n := by
  simp only [required, List.mem_range', one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨d - 1, by omega, by omega⟩

private theorem shows_iff (hr : 1 ≤ r) (hrn : r < n) (t : Trace n r c p)
    (u : ℕ) (hd : 0 < d) :
    Shows n (((n - 1) * read n p + r) * rep n (u + 1 + 1 + p.length)) d ↔
      d ∈ bag r c p := by
  have hc := borrow t
  let y := (read n p * n ^ (u + 1) + r * rep n (u + 1)) * n + (r - c)
  have he : ((n - 1) * read n p + r) * rep n (u + 1 + 1 + p.length) =
      y * n ^ p.length + other n p := by
    have e := rep_id (by omega : 2 ≤ n) (u + 1 + 1 + p.length)
    rw [add_mul, mul_right_comm, rep_add n (u + 1 + 1), rep_step n (u + 1)]
    rw [pow_add, pow_succ n (u + 1), rep_add n (u + 1 + 1), rep_step n (u + 1)] at e
    unfold y
    linear_combination read n p * e - arithmetic t +
      n ^ p.length * (Nat.sub_add_cancel (by omega : c ≤ r)).symm
  have hy : Shows n y d ↔ d = r - c ∨ d = r ∨ Shows n (read n p) d := by
    unfold y
    rw [show_one (by omega : r - c < n), show_mid hrn, eq_comm (a := r - c)]
  have h0 : ¬Shows n 0 d := by simp [Shows, hd.ne]
  have hpair := show_pair (d := d) t 0 y
  simp only [zero_mul, zero_add, h0, false_or, hy] at hpair
  rw [he, bag, List.mem_append]
  have hh := show_read (d := d) t 0
  simp only [zero_mul, zero_add, h0, or_false] at hh
  have hs : Shows n (read n p) d → Shows n (y * n ^ p.length + other n p) d :=
    fun h => show_prefix t _ (hy.mpr (.inr (.inr h)))
  have hm : (d = r - c ∨ d = r) ↔ d ∈ (if c = 0 then [r] else [r, r - 1]) := by
    rcases Nat.eq_zero_or_pos c with h|h
    · simp [h]
    · simp [show c = 1 by omega, or_comm]
  rw [← hm]
  clear * - hs hh hpair
  tauto

private theorem works_iff (hr : 1 ≤ r) (hrn : r < n) (t : Trace n r c p) :
    Works n ((n - 1) * read n p + r) ↔ required n ⊆ bag r c p := by
  constructor
  · rintro ⟨l, h⟩ d hd
    exact (shows_iff hr hrn t l (req.mp hd).1).mp
      (h _ (by omega) _ (req.mp hd).1 (req.mp hd).2)
  · intro h
    refine ⟨p.length + 2, ?_⟩
    intro l hl d hd hdn
    obtain ⟨u, rfl⟩ : ∃ u, l = u + 1 + 1 + p.length := ⟨l - (p.length + 2), by omega⟩
    exact (shows_iff hr hrn t u hd).mpr (h (req.mpr ⟨hd, hdn⟩))

/-! ### Two sums of digits -/

private def highs (r : ℕ) : Pairs → ℕ
  | [] => 0
  | (a, b) :: p => (if r < a + b then 1 else 0) + highs r p

private def wt (r : ℕ) (l : List ℕ) := (l.map (· - r)).sum

private theorem fields (hn : 2 ≤ n) (t : Trace n r d p) (hc : c ≤ 1)
    (e : a + b + d = r + n * c) :
    highs r ((a, b) :: p) = c + highs r p := by
  have hd := borrow t
  rw [highs]
  rcases Nat.eq_zero_or_pos c with h|h
  · simp [h] at e ⊢
    omega
  · have hc' : c = 1 := by omega
    rw [hc', mul_one] at e
    rw [hc', if_pos (by omega)]

private theorem flat_size (p : Pairs) : (flat p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [flat, ih]; omega

private theorem flat_sum (hn : 2 ≤ n) (t : Trace n r c p) :
    (flat p).sum = p.length * r + (n - 1) * highs r p + c := by
  induction t with
  | nil => simp [flat, highs]
  | @cons a b c d p _ _ hc e t ih =>
    rw [flat, List.sum_cons, List.sum_cons, ih, List.length_cons, fields hn t hc e]
    linear_combination e + c * (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm

private theorem triangular (l : ℕ) : 2 * (List.range' 1 l).sum = (l + 1) * l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range'_1_concat, List.sum_append, List.sum_singleton, mul_add, ih]; ring

private theorem all_sum (hn : 1 ≤ n) : 2 * (required n).sum = n * (n - 1) := by
  rw [required, triangular, Nat.sub_add_cancel hn]

private theorem contains {l : List ℕ} (h : required n ⊆ l) :
    ∃ z, l.Perm (required n ++ z) := by
  obtain ⟨l', hl', hs⟩ := (List.nodup_range' (s := 1) (n := n - 1)).subperm h
  obtain ⟨z, hz⟩ := hs.exists_perm_append
  exact ⟨z, hz.trans (hl'.append_right _)⟩

private theorem exact_cover {l : List ℕ} (h : required n ⊆ l) (e : l.length ≤ n - 1) :
    l.Perm (required n) :=
  ((List.nodup_range' (s := 1) (n := n - 1)).subperm h |>.perm_of_length_le
    (by simpa using e)).symm

private theorem sq_weight (h : required n ⊆ bag r c p) (hr : r < n) :
    (n - r) * (n - r - 1) ≤ 2 * wt r (flat p) := by
  have sub : List.range' (r + 1) (n - r - 1) ⊆ flat p := by
    intro d hd
    simp only [List.mem_range', one_mul] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    have mem := h ((req (d := r + 1 + i)).mpr ⟨by omega, by omega⟩)
    simp only [bag, List.mem_append] at mem
    rcases mem with m|m
    · exact m
    · split at m <;> simp at m <;> omega
  obtain ⟨l, hl, hs⟩ := (List.nodup_range' _).subperm sub
  obtain ⟨z, hz⟩ := hs.exists_perm_append
  have eq : ∀ j, (List.range' (r + 1) j).map (· - r) = List.range' 1 j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range'_1_concat, List.range'_1_concat, List.map_append, ih]
      simp [show r + 1 + j - r = 1 + j by omega]
  unfold wt
  rw [((hz.trans (hl.append_right z)).map (· - r)).sum_eq, List.map_append,
    eq, List.sum_append, mul_add, triangular, Nat.sub_add_cancel (by omega : 1 ≤ n - r)]
  omega

private theorem wt_step (ha : a < n) (hb : b < n) (hc : c ≤ 1)
    (e : a + b + d = r + n * c) (t : Trace n r d p) :
    wt r (flat ((a, b) :: p)) + c * d = (n - r) * c + wt r (flat p) := by
  have hd := borrow t
  simp only [flat, wt, List.map_cons, List.sum_cons]
  rcases Nat.eq_zero_or_pos c with h|h
  · simp [h] at e ⊢
    omega
  · have h' : c = 1 := by omega
    rw [h', mul_one] at e
    rw [h', one_mul, mul_one]
    omega

private theorem wt_bound (hn : 2 ≤ n) (t : Trace n r c p) :
    wt r (flat p) ≤ (n - r) * highs r p := by
  induction t with
  | nil => simp [flat, highs, wt]
  | @cons a b c d p ha hb hc e t ih =>
    rw [fields hn t hc e, mul_add]
    have := wt_step ha hb hc e t
    omega

private theorem enough (hr : 1 ≤ r) (hrn : r < n) (t : Trace n r c p)
    (h : required n ⊆ bag r c p) : n ≤ 2 * highs r p + r + 1 := by
  have lb := sq_weight h hrn
  have ub := wt_bound (by omega) t
  have : n - r - 1 ≤ 2 * highs r p :=
    Nat.le_of_mul_le_mul_left (by nlinarith only [lb, ub]) (by omega : 0 < n - r)
  omega

private def Tight (n r : ℕ) (p : Pairs) : Prop := wt r (flat p) = (n - r) * highs r p

private theorem tight_of_eq (hr : 1 ≤ r) (hrn : r < n) (t : Trace n r c p)
    (h : required n ⊆ bag r c p) (e : n = 2 * highs r p + r + 1) : Tight n r p := by
  have hq := sq_weight h hrn
  rw [show n - r - 1 = 2 * highs r p by omega] at hq
  exact le_antisymm (wt_bound (by omega) t) (by nlinarith only [hq])

private theorem tight_step (hn : 2 ≤ n) (ha : a < n) (hb : b < n)
    (hc : c ≤ 1) (e : a + b + d = r + n * c) (t : Trace n r d p)
    (h : Tight n r ((a, b) :: p)) : c * d = 0 ∧ Tight n r p := by
  unfold Tight at *
  rw [fields hn t hc e, mul_add] at h
  have := wt_step ha hb hc e t
  have := wt_bound hn t
  omega

private theorem high_limit (hn : 2 ≤ n) (t : Trace n r c p) (h : Tight n r p) :
    2 * highs r p ≤ p.length + c := by
  induction t with
  | nil => simp [highs]
  | @cons a b c d p ha hb hc e t ih =>
    obtain ⟨hd, ht⟩ := tight_step hn ha hb hc e t h
    rw [fields hn t hc e, List.length_cons]
    have := ih ht
    have := borrow t
    rcases Nat.mul_eq_zero.mp hd with h|h <;> omega

/-- Attaining both bounds forces the borrows to alternate. -/
private def Packed (n r c : ℕ) (p : Pairs) : Prop :=
  Tight n r p ∧ 2 * highs r p = p.length + c

private theorem packed_step (hn : 2 ≤ n) (ha : a < n) (hb : b < n)
    (hc : c ≤ 1) (e : a + b + d = r + n * c) (t : Trace n r d p)
    (h : Packed n r c ((a, b) :: p)) : c + d = 1 ∧ Packed n r d p := by
  obtain ⟨hs, ht⟩ := tight_step hn ha hb hc e t h.1
  have hp := h.2
  rw [fields hn t hc e, List.length_cons] at hp
  have := borrow t
  have := high_limit hn t ht
  refine ⟨?_, ht, ?_⟩ <;> rcases Nat.mul_eq_zero.mp hs with h|h <;> omega

/-! ### Comparing and constructing the outside digits -/

private theorem first_le {a' b' r' c' : ℕ} {p' : Pairs}
    (t : Trace n r' c' p') (hl : p.length = p'.length)
    (h : read n ((a, b) :: p) ≤ read n ((a', b') :: p')) :
    a ≤ a' ∧ (a = a' → read n p ≤ read n p') := by
  rw [read, read, hl] at h
  constructor
  · by_contra! e
    nlinarith only [(size t).1, h, Nat.mul_le_mul_right (n ^ p'.length) e]
  · intro e; rw [e] at h; omega

private def asc (n i : ℕ) : ℕ → Pairs
  | 0 => []
  | k + 1 => (i, n - 1 - i) :: asc n (i + 1) k

private theorem asc_ok (hn : i + k ≤ n) :
    Trace n (n - 1) 0 (asc n i k) ∧ (asc n i k).length = k ∧
    ∀ d, (i ≤ d ∧ d < i + k) ∨ (n - (i + k) ≤ d ∧ d < n - i) → d ∈ flat (asc n i k) := by
  induction k generalizing i with
  | zero => exact ⟨.nil, rfl, by intro d h; omega⟩
  | succ k ih =>
    obtain ⟨t, hl, hc⟩ := ih (i := i + 1) (by omega)
    rw [asc]
    refine ⟨.cons (by omega) (by omega) (by decide) (by simp; omega) t,
      by simp [hl], ?_⟩
    intro d h
    simp only [flat, List.mem_cons]
    by_cases e : d = i ∨ d = n - 1 - i
    · tauto
    · exact .inr (.inr (hc d (by omega)))

private theorem asc_le (hn : i + k ≤ n) (t : Trace n r c p) (hl : p.length = k)
    (hu : (flat p).Nodup) (hb : ∀ x ∈ flat p, i ≤ x) :
    read n (asc n i k) ≤ read n p := by
  induction k generalizing i p c with
  | zero => simp [asc, read]
  | succ k ih =>
    obtain ⟨⟨a, b⟩, q, rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by
      intro e; simp [e] at hl)
    rw [List.length_cons, Nat.succ.injEq] at hl
    by_contra! h
    rw [asc] at h
    obtain ⟨s, he, _⟩ := asc_ok (n := n) (i := i + 1) (k := k) (by omega)
    obtain ⟨le, next⟩ := first_le s (hl.trans he.symm) h.le
    have ae := le.antisymm (hb a (by simp [flat]))
    simp only [flat, List.nodup_cons] at hu
    have lo : ∀ x ∈ flat q, i + 1 ≤ x := by
      intro x hx
      have := hb x (by simp [flat, hx])
      have : a ≠ x := fun e => hu.1 (by simp [e, hx])
      omega
    cases t with
    | cons _ _ _ _ t =>
      have hr := ih (by omega) t hl hu.2.2 lo
      rw [read, read, he, hl, ae] at h
      omega

private def blocks (n r i w : ℕ) : ℕ → Pairs
  | 0 => []
  | k + 1 => (i, r - 1 - i) :: (r + i + w, n - i - w) :: blocks n r (i + 1) w k

private theorem blocks_ok {w : ℕ} (hi : 1 ≤ i) (hr : i + k ≤ r)
    (hn : r + i + k + w ≤ n) :
    Trace n r 0 (blocks n r i w k) ∧ (blocks n r i w k).length = 2 * k ∧
    ∀ x, (i ≤ x ∧ x < i + k) ∨ (r - i - k ≤ x ∧ x < r - i) ∨
      (r + i + w ≤ x ∧ x < r + i + w + k) ∨ (n - i - w - k < x ∧ x ≤ n - i - w) →
      x ∈ flat (blocks n r i w k) := by
  induction k generalizing i with
  | zero => exact ⟨.nil, rfl, by intro x h; omega⟩
  | succ k ih =>
    obtain ⟨t, hl, hc⟩ := ih (i := i + 1) (by omega) (by omega) (by omega)
    rw [blocks]
    have t' : Trace n r 1 ((r + i + w, n - i - w) :: blocks n r (i + 1) w k) :=
      .cons (by omega) (by omega) (by decide) (by simp; omega) t
    refine ⟨.cons (by omega) (by omega) (by decide) (by simp; omega) t',
      by simp [hl]; omega, ?_⟩
    intro x h
    simp only [flat, List.mem_cons]
    by_cases e : x = i ∨ x = r - 1 - i ∨ x = r + i + w ∨ x = n - i - w
    · tauto
    · exact .inr (.inr (.inr (.inr (hc x (by omega)))))

private theorem blocks_le {w : ℕ} (hi : 1 ≤ i) (hr : i + k ≤ r)
    (hn : r + i + k + w ≤ n) (t : Trace n r 0 p) (hl : p.length = 2 * k)
    (hp : Packed n r 0 p) (hu : (flat p).Nodup)
    (hb : ∀ x ∈ flat p, i ≤ x ∧ (r ≤ x → r + i + w ≤ x)) :
    read n (blocks n r i w k) ≤ read n p := by
  induction k generalizing i p with
  | zero => simp [blocks, read]
  | succ k ih =>
    cases t with
    | nil => simp at hl
    | @cons a b _ d q ha hb' h0 e t =>
      obtain ⟨h1, hp'⟩ := packed_step (by omega) ha hb' h0 e t hp
      rw [zero_add] at h1
      subst d
      cases t with
      | @cons u v _ d q h1 h2 h3 e' t =>
        obtain ⟨hd, hp''⟩ := packed_step (by omega) h1 h2 h3 e' t hp'
        have : d = 0 := by omega
        subst d
        simp only [List.length_cons] at hl
        have hq : q.length = 2 * k := by omega
        obtain ⟨s, hs, _⟩ := blocks_ok (n := n) (r := r) (i := i + 1) (k := k)
          (w := w) (by omega) (by omega) (by omega)
        have s' : Trace n r 1 ((r + i + w, n - i - w) :: blocks n r (i + 1) w k) :=
          .cons (by omega) (by omega) (by decide) (by simp; omega) s
        have ai := (hb a (by simp [flat])).1
        rw [mul_one] at e'
        have ui := (hb u (by simp [flat])).2 (by omega)
        by_contra! h
        rw [blocks] at h
        have len : q.length = (blocks n r (i + 1) w k).length := hq.trans hs.symm
        obtain ⟨le, next⟩ := first_le s' (by simpa using len) h.le
        have ae := le.antisymm ai
        have ue := (first_le s len (next ae)).1.antisymm ui
        simp only [flat, List.nodup_cons] at hu
        have lo : ∀ x ∈ flat q, i + 1 ≤ x ∧ (r ≤ x → r + (i + 1) + w ≤ x) := by
          intro x hx
          obtain ⟨l, g⟩ := hb x (by simp [flat, hx])
          have : a ≠ x := fun he => hu.1 (by simp [he, hx])
          have : u ≠ x := fun he => hu.2.2.1 (by simp [he, hx])
          omega
        have hle := ih (by omega) (by omega) (by omega) t hq hp'' hu.2.2.2.2 lo
        simp only [read, List.length_cons, len, ae, ue] at h
        omega

/-! ### Translating minimality into a bounded trace -/

private theorem minimize (hr : 1 ≤ r) (hrn : r < n) (t : Trace n r c p)
    (h : required n ⊆ bag r c p)
    (lower : ∀ r' c' p', 1 ≤ r' → r' < n → Trace n r' c' p' →
      p'.length = p.length → read n p' ≤ read n p → required n ⊆ bag r' c' p' →
      r ≤ r' ∧ read n p ≤ read n p') :
    Least n ((n - 1) * read n p + r) := by
  refine ⟨(works_iff hr hrn t).mpr h, ?_⟩
  intro j hj
  have hjp : j ≠ 0 := by
    rintro rfl
    obtain ⟨l, hl⟩ := hj
    obtain ⟨i, he⟩ := hl l le_rfl 1 (by decide) (by omega)
    simp at he
  let q := (j - 1) / (n - 1)
  let u := (j - 1) % (n - 1) + 1
  have hu : 1 ≤ u := Nat.succ_pos _
  have hun : u < n := by unfold u; have := Nat.mod_lt (j - 1) (by omega : 0 < n - 1); omega
  have eq : (n - 1) * q + u = j := by
    unfold u q
    rw [← add_assoc, Nat.div_add_mod]; omega
  by_cases hq : q ≤ read n p
  · obtain ⟨d, s, ts, hs, he⟩ := trace_exists hu hun _ q (hq.trans_lt (size t).1)
    rw [← eq, ← he, works_iff hu hun ts] at hj
    obtain ⟨le, le'⟩ := lower u d s hu hun ts hs (by rwa [he]) hj
    rw [← eq, ← he]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ le') le
  · have := Nat.mul_le_mul_left (n - 1) (show read n p + 1 ≤ q by omega)
    rw [mul_add, mul_one] at this
    omega

private theorem nodup_pos {l : List ℕ} (h : l.Perm (required n)) :
    l.Nodup ∧ ∀ x ∈ l, 1 ≤ x :=
  ⟨h.nodup_iff.mpr (List.nodup_range' _), fun _ hx => (req.mp (h.subset hx)).1⟩

private theorem leading
    (ha : a ≤ 1) (hb : b < n) (t : Trace n r d p)
    (e : a + b + d = r + n * 1) (hr : 1 ≤ r) : a = 1 ∧ r = 1 := by
  rw [mul_one] at e
  have := borrow t
  omega

/-- A digit-sum congruence with only one multiple in its possible range. -/
private theorem force {s : ℕ} (hs : 0 < s)
    (lo : n ≤ 2 * highs r p + r + 1)
    (eq : (n - 1) * (2 * highs r p + r) + s = (n - 1) * n) :
    n = 2 * highs r p + r + 1 ∧ s = n - 1 := by
  have lt : 2 * highs r p + r < n := by
    by_contra! h
    have := Nat.mul_le_mul_left (n - 1) h
    omega
  have e : n = 2 * highs r p + r + 1 := by omega
  exact ⟨e, by nlinarith only [eq, congrArg (fun t => (n - 1) * t) e]⟩

private theorem no_borrow (hn : n = 2 * (k + 1))
    (hr : 1 ≤ r) (t : Trace n r 1 p) (hl : p.length = k)
    (he : read n p ≤ read n (asc n 1 k))
    (hc : required n ⊆ bag r 1 p) : False := by
  cases t with
  | @cons a b _ d p ha hb h1 eq t =>
    cases k with
    | zero => simp at hl
    | succ k =>
      rw [asc] at he
      have st := (asc_ok (i := 2) (k := k) (n := n) (by omega))
      rw [List.length_cons, Nat.succ.injEq] at hl
      have ale := (first_le st.1 (hl.trans st.2.1.symm) he).1
      obtain ⟨ae, re⟩ := leading ale hb t eq hr
      subst a r
      have sub : required n ⊆ flat ((1, b) :: p) := by
        intro x hx
        have h := hc hx
        have hx0 := (req.mp hx).1.ne'
        simp [bag, flat, hx0] at h ⊢
        tauto
      have len := ((List.nodup_range' _).subperm sub).length_le
      rw [List.length_range', flat_size, List.length_cons] at len
      omega

private theorem least_even (hn : n = 2 * (k + 1)) :
    Least n ((n - 1) * read n (asc n 1 k) + (n - 1)) := by
  obtain ⟨t, hl, covers⟩ := asc_ok (n := n) (i := 1) (k := k) (by omega)
  apply minimize (by omega) (by omega) t
  · intro d hd
    have := req.mp hd
    simp only [bag, if_true, List.mem_append, List.mem_singleton]
    by_cases h : d = n - 1
    · exact .inr h
    · exact .inl (covers _ (by omega))
  intro r c p hr hrn tp hp he hc
  rw [hl] at hp
  have hz : c = 0 := by
    have := borrow tp
    by_contra! h
    have : c = 1 := by omega
    subst c
    exact no_borrow hn hr tp hp he hc
  subst c
  have hperm := exact_cover hc (by simp [bag, flat_size, hp]; omega)
  have sum := congrArg (2 * ·) hperm.sum_eq
  rw [all_sum (by omega), bag, if_pos rfl, List.sum_append, List.sum_singleton,
    flat_sum (by omega) tp] at sum
  have fin := force (s := r) hr (enough hr hrn tp hc) (by
    have ea : 2 * (p.length + 1) = n - 1 + 1 := by omega
    nlinarith only [sum, congrArg (fun t => t * r) ea])
  obtain ⟨hu, hb⟩ := nodup_pos hperm
  simp only [bag, if_true, List.nodup_append] at hu
  exact ⟨fin.2.ge, asc_le (by omega) tp hp hu.1 fun x hx =>
    hb x (List.mem_append_left _ hx)⟩

private theorem asc_read (n i k : ℕ) (hn : i + 1 + k ≤ n) :
    (n - 1) * read n (asc n (i + 1) k) + k + i =
      i * n^k + n * rep n k := by
  induction k generalizing i with
  | zero => simp [asc, read, rep]
  | succ k ih =>
    have he := (asc_ok (n := n) (i := i + 1 + 1) (k := k) (by omega)).2.1
    rw [asc, read, he, rep, pow_succ]
    have h := ih (i + 1) (by omega)
    linear_combination h + (i + 1) * n^k * (Nat.sub_add_cancel (by omega : 1 ≤ n))

private theorem rep_div (hn : 2 ≤ n) (l : ℕ) :
    (n^l - 1)/(n - 1) = rep n l := by
  rw [← rep_id hn, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < n - 1)]

/-- The even-base formula, including the binary case. -/
theorem even (m : ℕ) (hm : 1 ≤ m) (hn : n = 2 * m) :
    Least n ((n^m - 1)/(n - 1) + m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h := asc_read n 0 k (by omega)
  rw [rep_div (by omega), rep_step, show rep n k * n + 1 + (k + 1) - 1 =
    (n - 1) * read n (asc n 1 k) + (n - 1) by
      simp only [zero_mul, add_zero, zero_add] at h
      rw [mul_comm (rep n k)]
      omega]
  exact least_even hn

private theorem plus_type (hn : n = 4 * (k + 1) + 1) (hr : 1 ≤ r) (hrn : r < n)
    (t : Trace n r c p) (hl : p.length = 2 * k + 1) (h : required n ⊆ bag r c p) :
    c = 1 ∧ r = 2 * (k + 1) ∧ Packed n r c p ∧ (bag r c p).Perm (required n) := by
  have hd : c = 1 := by
    have := borrow t
    by_contra! hc
    have := ((List.nodup_range' _).subperm h).length_le
    simp [bag, show c = 0 by omega, flat_size, hl] at this
    omega
  subst c
  have perm := exact_cover h (by simp [bag, flat_size, hl]; omega)
  have sum := congrArg (2 * ·) perm.sum_eq
  rw [all_sum (by omega), bag, if_neg (by decide : (1 : ℕ) ≠ 0), List.sum_append,
    List.sum_cons, List.sum_singleton, flat_sum (by omega) t] at sum
  have e : 2 * (p.length + 2) = n - 1 + 2 := by omega
  have fin := force (s := 2 * r) (by omega) (enough hr hrn t h) (by
    nlinarith only [sum, congrArg (fun t => t * r) e, Nat.sub_add_cancel hr])
  exact ⟨rfl, by omega, ⟨tight_of_eq hr hrn t h fin.1, by omega⟩, perm⟩

private theorem least_plus (hn : n = 4 * (k + 1) + 1) (hr : r = 2 * (k + 1)) :
    Least n ((n - 1) * read n ((r + 1, n - 1) :: blocks n r 1 1 k) + r) := by
  obtain ⟨t, hl, cover⟩ := blocks_ok (n := n) (r := r) (i := 1) (w := 1) (k := k)
    (by decide) (by omega) (by omega)
  have ts : Trace n r 1 ((r + 1, n - 1) :: blocks n r 1 1 k) :=
    .cons (by omega) (by omega) (by decide) (by simp; omega) t
  apply minimize (by omega) (by omega) ts
  · intro d hd
    have := req.mp hd
    simp [bag, flat]
    by_cases h : d = r + 1 ∨ d = n - 1 ∨ d = r ∨ d = r - 1
    · tauto
    · exact .inr (.inr (.inl (cover _ (by omega))))
  intro u c p hu hun tp hp he hc
  rw [List.length_cons, hl] at hp
  obtain ⟨rfl, eu, packed, perm⟩ := plus_type hn hu hun tp hp hc
  rw [← hr] at eu
  subst u
  obtain ⟨nd, pos⟩ := nodup_pos perm
  refine ⟨le_rfl, ?_⟩
  cases tp with
  | @cons a b _ d p ha hb hc1 eq tp =>
    obtain ⟨hd, hpack⟩ := packed_step (by omega) ha hb hc1 eq tp packed
    have : d = 0 := by omega
    subst d
    rw [List.length_cons, Nat.succ.injEq] at hp
    rw [mul_one] at eq
    have ale := (first_le t (hp.trans hl.symm) he).1
    simp [bag, flat, List.nodup_append] at nd
    have ea : a = r + 1 := by omega
    have lo : ∀ x ∈ flat p, 1 ≤ x ∧ (r ≤ x → r + 1 + 1 ≤ x) := by
      intro x hx
      have := pos x (by simp [bag, flat, hx])
      have : x ≠ a := fun e => nd.1.2.1 (e ▸ hx)
      have : x ≠ r := (nd.2.2.2.2 _ hx).1
      omega
    have le := blocks_le (i := 1) (w := 1) (by decide) (by omega) (by omega) tp hp hpack
      nd.2.2.1 lo
    rw [read, read, hl, hp, ea]
    exact Nat.add_le_add_left le _

private theorem minus_zero (hn : n = 4 * k + 3) (hr : 1 ≤ r) (ale : a ≤ 1)
    (t : Trace n r c ((a, b) :: p)) (hl : p.length = 2 * k)
    (h : required n ⊆ bag r c ((a, b) :: p)) : c = 0 := by
  have := borrow t
  by_contra! hc
  have : c = 1 := by omega
  subst c
  obtain ⟨ae, re⟩ : a = 1 ∧ r = 1 := by
    cases t with
    | cons _ hb _ e tp => exact leading ale hb tp e hr
  subst a r
  have sub : required n ⊆ flat ((1, b) :: p) := by
    intro x hx
    have hm := h hx
    have hx0 := (req.mp hx).1.ne'
    simp [bag, flat, hx0] at hm ⊢
    tauto
  have perm := exact_cover sub (by rw [flat_size, List.length_cons]; omega)
  have sum := congrArg (2 * ·) perm.sum_eq
  rw [all_sum (by omega), flat_sum (by omega) t, List.length_cons, mul_one] at sum
  have hn' : n - 1 = 2 * (p.length + 1) := by omega
  have eq : (n - 1) * highs 1 ((1, b) :: p) + 1 = (n - 1) * (p.length + 1) := by
    nlinarith only [sum, congrArg (fun x => n * x) hn', congrArg (fun x => x * (p.length + 1))
      (Nat.sub_add_cancel (by omega : 1 ≤ n))]
  rcases le_or_gt (p.length + 1) (highs 1 ((1, b) :: p)) with le|lt
  · have := Nat.mul_le_mul_left (n - 1) le; omega
  · have := Nat.mul_le_mul_left (n - 1) lt
    rw [Nat.mul_succ (n - 1) (highs 1 ((1, b) :: p))] at this
    omega

/-- There is one spare slot. Its value is odd, so even that slot cannot be zero. -/
private theorem minus_pos (hn : n = 4 * k + 3) (t : Trace n r 0 p)
    (hl : p.length = 2 * k + 1) (h : required n ⊆ bag r 0 p) :
    ∀ x ∈ bag r 0 p, 1 ≤ x := by
  obtain ⟨z, perm⟩ := contains h
  have len := perm.length_eq
  simp [bag, flat_size, required] at len
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (show z.length = 1 by omega)
  have sum := congrArg (2 * ·) perm.sum_eq
  rw [List.sum_append, List.sum_singleton, mul_add, all_sum (by omega), bag,
    if_pos rfl, List.sum_append, List.sum_singleton, flat_sum (by omega) t] at sum
  have pos : 1 ≤ y := by
    rw [hl, hn, show 4 * k + 3 - 1 = 4 * k + 2 by omega] at sum
    ring_nf at sum
    omega
  intro x hx
  rcases List.mem_append.mp (perm.subset hx) with h|h
  · exact (req.mp h).1
  · rwa [List.mem_singleton.mp h]

private theorem minus_type (hn : n = 4 * k + 3) (hr : 1 ≤ r) (hrn : r < n)
    (t : Trace n r 0 ((1, b) :: p)) (hl : p.length = 2 * k)
    (hc : required n ⊆ bag r 0 ((1, b) :: p)) (head : ∃ v q, p = (1, v) :: q) :
    r = 2 * (k + 1) ∧ Trace n r 0 p ∧ Packed n r 0 p ∧
      (flat p).Nodup ∧ ∀ x ∈ flat p, 1 ≤ x ∧ x ≠ r := by
  have hx : 1 ∈ flat p := by obtain ⟨v, q, rfl⟩ := head; simp [flat]
  have sub : required n ⊆ b :: (flat p ++ [r]) := by
    intro x h
    have hm := hc h
    simp [bag, flat] at hm ⊢
    rcases hm with e|e
    · exact .inr (.inl (e.symm ▸ hx))
    · exact e
  have perm := exact_cover sub (by simp [flat_size, hl]; omega)
  obtain ⟨nd, pos⟩ := nodup_pos perm
  simp [List.nodup_append] at nd
  have h1 : 1 ≠ r := nd.2.2 1 hx
  have sum := congrArg (2 * ·) (perm.cons 1).sum_eq
  change 2 * (bag r 0 ((1, b) :: p)).sum = 2 * (1 :: required n).sum at sum
  rw [bag, if_pos rfl, List.sum_append, List.sum_singleton, flat_sum (by omega) t,
    List.length_cons, List.sum_cons, mul_add 2 1, all_sum (by omega)] at sum
  have fin := force (s := 2 * r - 2) (by omega) (enough hr hrn t hc) (by
    have e : 2 * (p.length + 2) = n - 1 + 2 := by omega
    nlinarith only [sum, congrArg (fun x => x * r) e, Nat.sub_add_cancel (by omega : 2 ≤ 2 * r)])
  have tight := tight_of_eq hr hrn t hc fin.1
  refine ⟨by omega, ?_, ?_, nd.2.1, fun x hm =>
    ⟨pos x (by simp [hm]), nd.2.2 x hm⟩⟩
  · cases t with
    | @cons _ _ _ d _ _ _ _ _ tp =>
      have h : d = 0 := by
        have := borrow tp
        by_contra! hd
        have : d = 1 := by omega
        subst d
        obtain ⟨v, q, rfl⟩ := head
        cases tp with
        | cons _ hb _ e tq => exact h1 (leading le_rfl hb tq e hr).2.symm
      exact h ▸ tp
  · cases t with
    | @cons _ _ _ d _ ha hb hc e tp =>
      have ht := (tight_step (by omega) ha hb hc e tp tight).2
      rw [fields (by omega) tp hc e] at fin
      exact ⟨ht, by omega⟩

private theorem least_minus (hn : n = 4 * k + 3) (hr : r = 2 * (k + 1)) :
    Least n ((n - 1) * read n ((1, r - 1) :: blocks n r 1 0 k) + r) := by
  obtain ⟨t, hl, cover⟩ := blocks_ok (n := n) (r := r) (i := 1) (w := 0) (k := k)
    (by decide) (by omega) (by omega)
  have ts : Trace n r 0 ((1, r - 1) :: blocks n r 1 0 k) :=
    .cons (by omega) (by omega) (by decide) (by simp; omega) t
  apply minimize (by omega) (by omega) ts
  · intro d hd
    have := req.mp hd
    simp [bag, flat]
    by_cases h : d = 1 ∨ d = r - 1 ∨ d = r
    · tauto
    · exact .inr (.inr (.inl (cover _ (by omega))))
  intro u c p hu hun tp hp he hc
  rw [List.length_cons, hl] at hp
  obtain ⟨⟨a, b⟩, p, rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by
    intro e; simp [e] at hp)
  rw [List.length_cons, Nat.succ.injEq] at hp
  obtain ⟨ale, next⟩ := first_le t (hp.trans hl.symm) he
  have hz := minus_zero hn hu ale tp hp hc
  subst c
  have pos := minus_pos hn tp (by simp [hp]) hc
  have ae := ale.antisymm (pos a (by simp [bag, flat]))
  subst a
  have he' := next rfl
  rw [read, read, hl, hp]
  cases k with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    have := pos b (by simp [bag, flat])
    cases tp with
    | cons _ _ _ e t =>
      rw [mul_zero] at e
      exact ⟨by omega, le_rfl⟩
  | succ k =>
    have hx : ∃ v q, p = (1, v) :: q := by
      obtain ⟨⟨a, b'⟩, q, rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by
        intro e; simp [e] at hp)
      rw [blocks] at he' t hl
      cases t with
      | cons _ _ _ _ tail =>
        have al := (first_le tail (by simpa using hp.trans hl.symm) he').1
        have := pos a (by simp [bag, flat])
        exact ⟨b', q, by rw [show a = 1 by omega]⟩
    obtain ⟨eu, tq, pack, nd, lo⟩ := minus_type hn hu hun tp hp hc hx
    rw [← hr] at eu
    subst u
    refine ⟨le_rfl, Nat.add_le_add_left ?_ _⟩
    apply blocks_le (by decide) (by omega) (by omega) tq hp pack nd
    intro x hm
    have := lo x hm
    omega

/-! ### Reading off the two odd-base formulas -/

private theorem blocks_read {w : ℕ} (hr : i + 1 + k ≤ r) (hn : r + (i + 1) + k + w ≤ n) :
    (n - 1) * read n (blocks n r (i + 1) w k) + k + i =
    i * n^(2 * k) + rep (n^2) k * (n^2 + (n - 1) * (r + w)) := by
  induction k generalizing i with
  | zero => simp [blocks, read, rep]
  | succ k ih =>
    have e := (blocks_ok (i := i + 1 + 1) (n := n) (r := r) (k := k) (w := w)
      (by omega) (by omega) (by omega)).2.1
    have h := ih (i := i + 1) (by omega) (by omega)
    rw [blocks, read, read, List.length_cons, e, rep, ← pow_mul, Nat.mul_succ,
      pow_add, pow_succ]
    linear_combination h + ((i + 1) * n + (i + 1)) * n^(2 * k)*
      (Nat.sub_add_cancel (by omega : 1 ≤ n))

private theorem square_id (hn : 2 ≤ n) (k : ℕ) :
    (n^2 - 1) * rep (n^2) k + 1 = n^(2 * k) := by
  rw [rep_id (by nlinarith : 2 ≤ n^2), pow_mul]

private theorem closed {x y : ℕ} (hn : 2 ≤ n)
    (e : 2 * x = (n^2 + 1) * rep (n^2) k + 2 * y) :
    x = (n^(2 * k) - 1) * (n^2 + 1)/(2 * (n^2 - 1)) + y := by
  have : 2 * (x - y) = (n^2 + 1) * rep (n^2) k := by omega
  have eq : (n^(2 * k) - 1) * (n^2 + 1) = 2 * (n^2 - 1) * (x - y) := by
    rw [← square_id hn, Nat.add_sub_cancel]
    linear_combination (n^2 - 1) * this.symm
  have hn2 : 2 ≤ n^2 := by nlinarith
  rw [eq, Nat.mul_div_cancel_left _ (by omega : 0 < 2 * (n^2 - 1))]
  omega

/-- Bases congruent to one modulo four. -/
theorem oddPlus (m : ℕ) (hm : 1 ≤ m) (hn : n = 4 * m + 1) :
    Least n ((n^(2 * m) - 1) * (n^2 + 1)/(2 * (n^2 - 1)) + m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let r := 2 * (k + 1)
  have hr : r = 2 * (k + 1) := rfl
  have sol := least_plus hn hr
  convert sol using 1
  symm
  apply closed (by omega)
  have h := blocks_read (i := 0) (k := k) (w := 1) (r := r) (n := n) (by omega) (by omega)
  simp only [zero_add, zero_mul, add_zero] at h
  have len := (blocks_ok (i := 1) (k := k) (w := 1) (r := r) (n := n)
    (by decide) (by omega) (by omega)).2.1
  have e : 2 * (r + 1) * (n - 1) = n^2 - 1 := by
    have eq : 2 * (r + 1) = n + 1 := by omega
    rw [eq]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ n),
      Nat.sub_add_cancel (by nlinarith : 1 ≤ n^2)]
  rw [read, len, rep, ← pow_mul, Nat.succ_eq_add_one k]
  have hn2 : 1 ≤ n^2 := by nlinarith
  linear_combination 2 * h + (n^(2 * k) + rep (n^2) k) * e + 2 * (square_id (by omega : 2 ≤ n) k) +
    2 * hr + n^(2 * k) * (Nat.sub_add_cancel hn2) + rep (n^2) k * (Nat.sub_add_cancel hn2).symm

/-- Bases congruent to three modulo four. -/
theorem oddMinus (m : ℕ) (hm : 1 ≤ m) (hn : n = 4 * m - 1) :
    Least n ((n^(2 * m - 2) - 1) * (n^2 + 1)/(2 * (n^2 - 1)) + m + n^(2 * m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let r := 2 * (k + 1)
  have hr : r = 2 * (k + 1) := rfl
  have sol := least_minus (n := n) (k := k) (by omega) hr
  rw [show 2 * (k + 1) - 2 = 2 * k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, add_assoc]
  convert sol using 1
  symm
  apply closed (by omega)
  have h := blocks_read (i := 0) (k := k) (w := 0) (r := r) (n := n) (by omega) (by omega)
  simp only [zero_add, zero_mul, add_zero] at h
  have len := (blocks_ok (i := 1) (k := k) (w := 0) (r := r) (n := n)
    (by decide) (by omega) (by omega)).2.1
  have e : 2 * r * (n - 1) = n^2 - 1 := by
    have eq : 2 * r = n + 1 := by omega
    rw [eq]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ n),
      Nat.sub_add_cancel (by nlinarith : 1 ≤ n^2)]
  rw [read, len, pow_succ n (2 * k), Nat.succ_eq_add_one k]
  have hn2 : 1 ≤ n^2 := by
    have : 2 ≤ n := by omega
    nlinarith
  linear_combination 2 * h + rep (n^2) k * e + 2 * (square_id (by omega : 2 ≤ n) k) +
    2 * hr + 2 * n^(2 * k) * (Nat.sub_add_cancel (by omega : 1 ≤ n)) +
    rep (n^2) k * (Nat.sub_add_cancel hn2).symm

end RepunitCover
