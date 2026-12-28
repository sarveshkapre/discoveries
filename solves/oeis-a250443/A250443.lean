import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact order for Hardin's arrays with monotone adjacent sums

For entries 0 through q in w columns, a parity chain has rank q * w.
Two differences expose the first coefficient at which the parity pieces
differ. The proof counts actual arrays and uses no enumerative formula
for plane partitions.
-/

noncomputable section

namespace ParityRows

open Finset Function
open scoped Classical

abbrev Seq := ℕ → ℚ

variable {q w k : ℕ}

def Horizontal (a : Fin w → Fin (q + 1)) : Prop :=
  ∀ i j : Fin w, j.val = i.val + 2 → a i ≤ a j

abbrev Row (q w : ℕ) := {a : Fin w → Fin (q + 1) // Horizontal a}

def baseRow (q w : ℕ) : Row q w := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

def rank (a : Row q w) : ℕ := ∑ i, (a.val i).val

private theorem max_rank (a : Row q w) : rank a ≤ q * w := by
  calc
    _ ≤ ∑ _ : Fin w, q := sum_le_sum fun i _ => Nat.le_of_lt_succ (a.val i).isLt
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, mul_comm q w]; rfl

private theorem rank_lt {a b : Row q w} (h : a < b) : rank a < rank b := by
  unfold rank
  apply sum_lt_sum (fun i _ => (show (a.val i).val ≤ (b.val i).val from h.le i))
  by_contra! hn
  apply h.not_ge
  exact fun i => hn i (mem_univ i)

/-- Increment the rightmost nonmaximal entry. -/
private theorem next (a : Row q w) (h : rank a < q * w) :
    ∃ b, a < b ∧ rank b = rank a + 1 := by
  let s := univ.filter fun i => (a.val i).val < q
  have hs : s.Nonempty := by
    by_contra he
    have hx (i : Fin w) : (a.val i).val = q := by
      have he' : ¬(a.val i).val < q := fun u => he ⟨i, mem_filter.mpr ⟨mem_univ _, u⟩⟩
      omega
    simp [rank, hx, mul_comm] at h
  let i := s.max' hs
  have hi : (a.val i).val < q := (mem_filter.mp (max'_mem s hs)).2
  let y : Fin w → Fin (q + 1) := fun j =>
    if j = i then ⟨(a.val i).val + 1, by omega⟩ else a.val j
  have hu (j) : a.val j ≤ y j := by
    by_cases hj : j = i
    · subst j
      simp [y, Fin.le_def]
    · simp [y, hj]
  have hy : Horizontal y := by
    intro j l e
    by_cases hj : j = i
    · subst j
      have hf : ¬ (a.val l).val < q := by
        intro hl
        have hm : l ≤ i := le_max' s l (mem_filter.mpr ⟨mem_univ _, hl⟩)
        omega
      exact le_trans (show y i ≤ a.val l by omega) (hu l)
    · exact le_trans (by rw [show y j = a.val j by simp [y, hj]]; exact a.property j l e) (hu l)
  let b : Row q w := ⟨y, hy⟩
  have hr : rank b = rank a + 1 := by
    have hd (j : Fin w) : (b.val j).val = (a.val j).val + if i = j then 1 else 0 := by
      by_cases hj : j = i
      · subst j; simp [b, y]
      · simp [b, y, hj, Ne.symm hj]
    simp [rank, hd, sum_add_distrib]
  refine ⟨b, lt_of_le_of_ne hu ?_, hr⟩
  intro he
  rw [he] at hr
  omega

/-- Weak chains of k rows above the starting row. -/
abbrev Chain (a : Row q w) (k : ℕ) :=
  {x : Fin k → Row q w // Monotone x ∧ ∀ i, a ≤ x i}

def count (a : Row q w) : Seq := fun k => Nat.card (Chain a k)

private def split (a : Row q w) (k : ℕ) :
    Chain a (k + 1) ≃ (b : {b : Row q w // a ≤ b}) × Chain b.val k where
  toFun x :=
    ⟨⟨x.val 0, x.property.2 0⟩, ⟨fun i => x.val i.succ,
      fun _ _ h => x.property.1 (Fin.succ_le_succ_iff.mpr h),
      fun _ => x.property.1 (Fin.zero_le _)⟩⟩
  invFun p := ⟨Fin.cons p.1.val p.2.val, by
    constructor
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact le_rfl
      · exact p.2.property.2 _
      · simp at h
      · exact p.2.property.1 (Fin.succ_le_succ_iff.mp h)
    · intro i
      cases i using Fin.cases
      · exact p.1.property
      · exact p.1.property.trans (p.2.property.2 _)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> rfl
  right_inv _ := rfl

private def above (a : Row q w) := univ.filter fun b : Row q w => a ≤ b

private theorem diff_count (a : Row q w) :
    fwdDiff 1 (count a) = ∑ b ∈ (above a).erase a, count b := by
  funext k
  have ha : a ∈ above a := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have hc : count a (k + 1) = ∑ b ∈ above a, count b k := by
    unfold count
    rw [Nat.card_congr (split a k), Nat.card_sigma, Nat.cast_sum]
    exact (sum_subtype (above a) (p := fun b => a ≤ b)
      (fun b => by simp [above]) (fun b => (Nat.card (Chain b k) : ℚ))).symm
  rw [fwdDiff, hc, ← add_sum_erase _ _ ha, sum_apply]
  ring

private theorem rank_difference (a : Row q w) (d t : ℕ) :
    0 ≤ (fwdDiff 1)^[d] (count a) t ∧
      (0 < (fwdDiff 1)^[d] (count a) t ↔ rank a + d ≤ q * w) := by
  induction d generalizing a with
  | zero =>
    have : Nonempty (Chain a t) :=
      ⟨⟨fun _ => a, fun _ _ _ => le_rfl, fun _ => le_rfl⟩⟩
    have h : 0 < count a t := by
      unfold count
      exact_mod_cast Nat.card_pos (α := Chain a t)
    exact ⟨h.le, iff_of_true h (max_rank a)⟩
  | succ d ih =>
    rw [iterate_succ_apply, diff_count, fwdDiff_iter_finsetSum, sum_apply]
    have h₀ (b : Row q w) (_ : b ∈ (above a).erase a) := (ih b).1
    refine ⟨sum_nonneg h₀, ?_⟩
    constructor
    · intro h
      by_contra! hn
      apply h.ne'
      refine sum_eq_zero fun b hb => ?_
      obtain ⟨hne, he⟩ := mem_erase.mp hb
      have hlt := rank_lt (lt_of_le_of_ne (mem_filter.mp he).2 (Ne.symm hne))
      exact le_antisymm (le_of_not_gt fun hg => by have := (ih b).2.mp hg; omega) (ih b).1
    · intro h
      obtain ⟨b, he, hb⟩ := next a (by omega)
      exact sum_pos' h₀ ⟨b, mem_erase.mpr ⟨he.ne', mem_filter.mpr ⟨mem_univ _, he.le⟩⟩,
        (ih b).2.mpr (by omega)⟩

def Highest (f : Seq) (d : ℕ) (a : ℚ) : Prop :=
  (fwdDiff 1)^[d] f = fun _ => a

def chains (q w : ℕ) := count (baseRow q w)

theorem chains_highest (q w : ℕ) :
    ∃ a : ℚ, 0 < a ∧ Highest (chains q w) (q * w) a := by
  let x := baseRow q w
  let f := (fwdDiff 1)^[q * w] (count x)
  have hx : rank x = 0 := by simp [x, rank, baseRow]
  refine ⟨f 0, (rank_difference x (q * w) 0).2.mpr (by omega), ?_⟩
  change f = fun _ => f 0
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := rank_difference x (q * w + 1) t
    have hz := le_antisymm (le_of_not_gt (mt h.2.mp (by omega))) h.1
    rw [iterate_succ_apply', fwdDiff] at hz
    exact (sub_eq_zero.mp hz).trans ih

private theorem product_step (f g : Seq) :
    fwdDiff 1 (f * g) = fwdDiff 1 f * (fun t => g (t + 1)) + f * fwdDiff 1 g := by
  funext t
  simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
  ring

variable {f g : Seq} {d e : ℕ} {a b : ℚ}

private theorem Highest.shift (hf : Highest f d a) :
    Highest (fun t => f (t + 1)) d a := by
  unfold Highest at *
  exact funext fun t => (fwdDiff_iter_comp_add 1 f 1 d t).trans (congrFun hf _)

private theorem Highest.diff (hf : Highest f (d + 1) a) : Highest (fwdDiff 1 f) d a := by
  simpa only [Highest, iterate_succ_apply] using hf

theorem Highest.mul (hf : Highest f d a) (hg : Highest g e b) :
    Highest (f * g) (d + e) ((d + e).choose d * a * b) := by
  induction d generalizing f e g with
  | zero =>
    have he : f = fun _ => a := hf
    rw [he]
    change Highest (a • g) _ _
    simpa only [Highest, zero_add, fwdDiff_iter_const_smul, Nat.choose_zero_right,
      Nat.cast_one, one_mul, show (fwdDiff 1)^[e] g = _ from hg] using
      (show a • (fun _ : ℕ => b) = (fun _ => a * b) from rfl)
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      have he : g = fun _ => b := hg
      rw [he, mul_comm]
      change Highest (b • f) _ _
      unfold Highest at *
      rw [add_zero, Nat.choose_self, Nat.cast_one, one_mul, fwdDiff_iter_const_smul,
        hf, mul_comm a b]
      rfl
    | succ e ih' =>
      have h := ih hf.diff hg.shift
      have h' := ih' hg.diff
      unfold Highest at *
      rw [Nat.add_succ, iterate_succ_apply, product_step, fwdDiff_iter_add]
      rw [show d + 1 + e = d + (e + 1) by omega] at h' ⊢
      rw [h, h', Nat.choose_succ_succ]
      funext
      simp only [Pi.add_apply, Nat.cast_add]
      ring

abbrev Grid (q w r : ℕ) :=
  {x : Fin r → Row q w // ∀ i j, j.val = i.val + 2 → x i ≤ x j}

def total (q w : ℕ) : Seq := fun r => Nat.card (Grid q w r)

/-- Cancelling the shared term gives the distance - two test in each direction. -/
theorem overlap (x y z : ℕ) : x + y ≤ y + z ↔ x ≤ z := by omega

private theorem adjacent_mono {m : ℕ} (x : Fin m → Row q w)
    (h : ∀ i j, j.val = i.val + 1 → x i ≤ x j) : Monotone x := by
  rintro i ⟨j, hj⟩ e
  change i.val ≤ j at e
  induction j, e using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h _ _ rfl)

private def lane {r m : ℕ} (b : ℕ) (h : ∀ i : Fin m, 2 * i.val + b < r)
    (u : Grid q w r) : Chain (baseRow q w) m :=
  ⟨fun i => u.val ⟨2 * i.val + b, h i⟩, adjacent_mono _ (fun i j e => u.property _ _ (by
    simp only; omega)), fun _ _ => Fin.zero_le _⟩

private def splitGrid {r l m : ℕ} (hr : r = l + m) (hl : m ≤ l) (hu : l ≤ m + 1)
    (x : Grid q w r) : Chain (baseRow q w) l × Chain (baseRow q w) m :=
  (lane 0 (fun _ => by omega) x, lane 1 (fun _ => by omega) x)

private def merge {r l m : ℕ} (hr : r = l + m) (hl : m ≤ l) (hu : l ≤ m + 1)
    (x : Chain (baseRow q w) l) (y : Chain (baseRow q w) m) (i : Fin r) : Row q w :=
  if h : i.val % 2 = 0 then x.val ⟨i.val / 2, by omega⟩ else y.val ⟨i.val / 2, by omega⟩

private theorem split_bij {r l m : ℕ} (hr : r = l + m) (hl : m ≤ l) (hu : l ≤ m + 1) :
    Bijective (splitGrid (q := q) (w := w) hr hl hu) := by
  constructor
  · intro x y e
    apply Subtype.ext
    funext i
    by_cases h : i.val % 2 = 0
    · have he := congrFun (congrArg Subtype.val (congrArg Prod.fst e))
        (⟨i.val / 2, by omega⟩ : Fin l)
      simp only [splitGrid, lane] at he
      have hi : i = ⟨2 * (i.val / 2) + 0, by omega⟩ := Fin.ext (by simp only; omega)
      exact (congrArg x.val hi).trans (he.trans (congrArg y.val hi.symm))
    · have he := congrFun (congrArg Subtype.val (congrArg Prod.snd e))
        (⟨i.val / 2, by omega⟩ : Fin m)
      simp only [splitGrid, lane] at he
      have hi : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by simp only; omega)
      exact (congrArg x.val hi).trans (he.trans (congrArg y.val hi.symm))
  · rintro ⟨x, y⟩
    have hg (i j : Fin r) (e : j.val = i.val + 2) :
        merge hr hl hu x y i ≤ merge hr hl hu x y j := by
      unfold merge
      split <;> split
      · apply x.property.1; simp only [Fin.mk_le_mk]; omega
      · omega
      · omega
      · apply y.property.1; simp only [Fin.mk_le_mk]; omega
    refine ⟨⟨merge hr hl hu x y, hg⟩, ?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> simp only [splitGrid, lane, merge]
    · rw [dif_pos (by omega)]
      exact congrArg x.val (Fin.ext (by simp only; omega))
    · rw [dif_neg (by omega)]
      exact congrArg y.val (Fin.ext (by simp only; omega))

theorem factor {r l m : ℕ} (hr : r = l + m) (hl : m ≤ l) (hu : l ≤ m + 1) :
    total q w r = chains q w l * chains q w m := by
  unfold total chains count
  rw [Nat.card_congr (Equiv.ofBijective _ (split_bij hr hl hu)), Nat.card_prod, Nat.cast_mul]

theorem even_count (q w t : ℕ) : total q w (2 * t) = chains q w t ^ 2 := by
  rw [factor (l := t) (m := t) (by omega) le_rfl (by omega), sq]

theorem odd_count (q w t : ℕ) : total q w (2 * t + 1) = chains q w (t + 1) * chains q w t :=
  factor (by omega) (by omega) le_rfl

private theorem by_parity (f : Seq) (d t r : ℕ) :
    (fwdDiff 2)^[d] f (2 * t + r) =
      (fwdDiff 1)^[d] (fun i => f (2 * i + r)) t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    simp only [iterate_succ_apply', fwdDiff]
    rw [show 2 * t + r + 2 = 2 * (t + 1) + r by omega, ih, ih]

private theorem even_second (q w : ℕ) :
    (fun t => (fwdDiff 1)^[2] (total q w) (2 * t + 0)) =
      fwdDiff 1 (chains q w) * fwdDiff 1 (chains q w) := by
  funext t
  change (total q w (2 * t + 1 + 1) - total q w (2 * t + 1)) -
    (total q w (2 * t + 1) - total q w (2 * t)) = _
  rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, even_count, odd_count, even_count]
  simp only [Pi.mul_apply, fwdDiff]
  ring

private theorem odd_second (q w : ℕ) :
    (fun t => (fwdDiff 1)^[2] (total q w) (2 * t + 1)) =
      (fun t => chains q w (t + 1)) * (fwdDiff 1)^[2] (chains q w) := by
  funext t
  change (total q w (2 * t + 1 + 1 + 1) - total q w (2 * t + 1 + 1)) -
    (total q w (2 * t + 1 + 1) - total q w (2 * t + 1)) = _
  rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, odd_count, even_count, odd_count]
  simp only [Pi.mul_apply, show (2 : ℕ) = 1 + 1 from rfl, iterate_succ_apply, iterate_zero_apply,
    fwdDiff]
  ring

def residual (f : Seq) (m : ℕ) : Seq := (fwdDiff 2)^[2 * m + 2] ((fwdDiff 1)^[2] f)

/-- Two strictly different positive constants remain after all but
    one factor at each of 1 and −1 have been applied. -/
theorem separate {m : ℕ} (h : q * w = m + 2) :
    ∃ A B : ℚ, 0 < B ∧ B < A ∧ ∀ t,
      residual (total q w) m (2 * t) = A ∧ residual (total q w) m (2 * t + 1) = B := by
  obtain ⟨c, hc, he⟩ := chains_highest q w
  rw [h] at he
  have u := he.diff.mul he.diff
  have v := he.shift.mul he.diff.diff
  rw [show m + 1 + (m + 1) = 2 * m + 2 by omega] at u
  rw [show m + 2 + m = 2 * m + 2 by omega] at v
  have hp : 0 < (2 * m + 2).choose (m + 2) := Nat.choose_pos (by omega)
  have lt : (2 * m + 2).choose (m + 2) < (2 * m + 2).choose (m + 1) := by
    have hj := Nat.choose_succ_right_eq (2 * m + 2) (m + 1)
    rw [show 2 * m + 2 - (m + 1) = m + 1 by omega] at hj
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ m + 1 by omega)
    exact (Nat.mul_lt_mul_of_pos_left (by omega) hp).trans_eq hj
  refine ⟨((2 * m + 2).choose (m + 1) : ℚ) * c * c, ((2 * m + 2).choose (m + 2) : ℚ) * c * c,
    mul_pos (mul_pos (by exact_mod_cast hp) hc) hc,
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast lt) hc) hc,
    fun t => ⟨?_, ?_⟩⟩
  · rw [residual, ← Nat.add_zero (2 * t), by_parity, even_second]
    exact congrFun u t
  · rw [residual, by_parity, odd_second]
    exact congrFun v t

open Polynomial

def step : Module.End ℚ Seq where
  toFun f t := f (t + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Polynomial action of the forward shift. -/
def run (p : ℚ[X]) (f : Seq) := aeval step p f

private theorem run_mul (p r : ℚ[X]) (f : Seq) :
    run (p * r) f = run p (run r f) := by
  simp only [run, map_mul, Module.End.mul_apply]

private theorem run_shift (p : ℚ[X]) (f : Seq) (t : ℕ) :
    run p (fun n => f (n + t)) = fun n => run p f (n + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [add_comm t 1, ← add_assoc]
    change run p (step (fun n => f (n + t))) = step (fun n => run p f (n + t))
    rw [← ih]
    have h (g : Seq) : run X g = step g := by simp [run]
    rw [← h, ← h, ← run_mul, ← run_mul, mul_comm]

variable {p r : ℚ[X]}

private theorem factor_root (a : ℚ) (hf : f ≠ 0) (hx : run (X - C a) f = 0)
    (hp : run p f = 0) : X - C a ∣ p := by
  have h := p.modByMonic_add_div (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval, mul_comm] at h
  rw [← h] at hp
  have hz : run (C (p.eval a)) f + run (p /ₘ (X - C a)) (run (X - C a) f) = 0 := by
    rw [← run_mul]
    simpa only [run, map_add, LinearMap.add_apply] using hp
  rw [hx] at hz
  simp only [run, map_zero, add_zero, aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply] at hz
  exact dvd_iff_isRoot.mpr ((smul_eq_zero.mp hz).resolve_right hf)

private theorem factor_power (a : ℚ) (i : ℕ)
    (hx : run ((X - C a) ^ (i + 1)) f = 0)
    (hn : run ((X - C a) ^ i) f ≠ 0) (hp : run p f = 0) :
    (X - C a) ^ (i + 1) ∣ p := by
  induction i generalizing f p with
  | zero =>
    simp only [Nat.reduceAdd, pow_one] at hx ⊢
    simp only [pow_zero, run, map_one, Module.End.one_apply] at hn
    exact factor_root a hn hx hp
  | succ i ih =>
    have hh : run p (run ((X - C a) ^ (i + 1)) f) = 0 := by
      rw [← run_mul, mul_comm, run_mul, hp]
      exact map_zero _
    have hd := factor_root a hn (by rw [← run_mul, ← pow_succ']; exact hx) hh
    obtain ⟨b, rfl⟩ := hd
    rw [mul_comm, run_mul] at hp
    rw [pow_succ, run_mul] at hx hn
    obtain ⟨c, hc⟩ := ih hx hn hp
    exact ⟨c, by rw [hc, pow_succ' _ (i + 1), mul_assoc]⟩

private theorem force (a : ℚ) (i : ℕ)
    (hx : run ((X - C a) ^ (i + 1) * r) f = 0)
    (hn : run ((X - C a) ^ i * r) f ≠ 0)
    (hp : run p f = 0) : (X - C a) ^ (i + 1) ∣ p := by
  rw [run_mul] at hx hn
  apply factor_power a i hx hn
  rw [← run_mul, mul_comm, run_mul, hp]
  exact map_zero _

def core (m : ℕ) : ℚ[X] := (X - 1) ^ (2 * m + 2 + 2) * (X + 1) ^ (2 * m + 2)

private theorem run_core (m : ℕ) (f : Seq) : run (core m) f = residual f m := by
  have he : core m = (X ^ 2 - 1) ^ (2 * m + 2) * (X - 1) ^ 2 := by
    rw [core, show (X ^ 2 - 1 : ℚ[X]) = (X - 1) * (X + 1) by ring,
      mul_pow, pow_add (X - 1)]
    ring
  have h₁ : ⇑(aeval step (X - 1 : ℚ[X])) = fwdDiff 1 := by
    rw [map_sub, aeval_X, map_one]
    rfl
  have h₂ : ⇑(aeval step (X ^ 2 - 1 : ℚ[X])) = fwdDiff 2 := by
    rw [map_sub, map_pow, aeval_X, map_one, sq]
    rfl
  rw [he, run_mul]
  simp only [run, map_pow, Module.End.pow_apply, h₁, h₂, residual]

def characteristic (d : ℕ) : ℚ[X] := (X - 1) ^ (2 * d + 1) * (X + 1) ^ (2 * d - 1)

private theorem expanded (m : ℕ) :
    characteristic (m + 2) = (X ^ 2 - 1) * core m := by
  unfold characteristic core
  rw [show 2 * (m + 2) + 1 = 2 * m + 2 + 2 + 1 by omega,
      show 2 * (m + 2) - 1 = 2 * m + 2 + 1 by omega,
      pow_succ (X - 1), pow_succ (X + 1)]
  ring

private theorem period_pair {u : Seq} {A B : ℚ} (h : ∀ t, u (2 * t) = A ∧ u (2 * t + 1) = B)
    (hp : 0 < B) (hlt : B < A) (t : ℕ) :
    u (t + 2) = u t ∧ u (t + 1) ≠ u t ∧ 0 < u (t + 1) + u t := by
  obtain ⟨h₁, h₂⟩ := h (t / 2)
  obtain ⟨h₃, h₄⟩ := h (t / 2 + 1)
  rcases show t % 2 = 0 ∨ t % 2 = 1 by omega with ht | ht
  · rw [show 2 * (t / 2) = t by omega] at h₁ h₂
    rw [show 2 * (t / 2 + 1) = t + 2 by omega] at h₃
    exact ⟨h₃.trans h₁.symm, by linarith, by linarith⟩
  · rw [show 2 * (t / 2) + 1 = t by omega] at h₂
    rw [show 2 * (t / 2 + 1) = t + 1 by omega] at h₃ h₄
    exact ⟨h₄.trans h₂.symm, by linarith, by linarith⟩

private theorem criteria (m : ℕ) (f : Seq)
    (h : ∀ t, run (core m) f (t + 2) = run (core m) f t ∧
      run (core m) f (t + 1) ≠ run (core m) f t ∧
      0 < run (core m) f (t + 1) + run (core m) f t) :
    run (characteristic (m + 2)) f = 0 ∧
      run ((X + 1) * core m) f ≠ 0 ∧ run ((X - 1) * core m) f ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [expanded, run_mul]
    funext t
    simp only [run, map_sub, map_mul, aeval_X, map_one, sq, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.one_apply, Pi.sub_apply, Pi.zero_apply]
    exact sub_eq_zero.mpr (h t).1
  · rw [run_mul]
    intro he
    have e := congrFun he 0
    simp only [run, map_add, aeval_X, map_one, LinearMap.add_apply, Module.End.one_apply,
      Pi.add_apply, Pi.zero_apply] at e
    exact (h 0).2.2.ne' e
  · rw [run_mul]
    intro he
    have e := congrFun he 0
    simp only [run, map_sub, aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply,
      Pi.sub_apply, Pi.zero_apply] at e
    exact (h 0).2.1 (sub_eq_zero.mp e)

private theorem minimal (m : ℕ) (f : Seq)
    (h : ∀ t, run (core m) f (t + 2) = run (core m) f t ∧
      run (core m) f (t + 1) ≠ run (core m) f t ∧
      0 < run (core m) f (t + 1) + run (core m) f t) (p : ℚ[X]) :
    run p f = 0 ↔ characteristic (m + 2) ∣ p := by
  obtain ⟨hz, hp, hn⟩ := criteria m f h
  constructor
  · intro he
    have hc : IsCoprime (X - 1 : ℚ[X]) (X + 1) := by
      simpa using (isCoprime_X_sub_C_of_isUnit_sub (a := (1 : ℚ)) (b := -1)
        (by norm_num))
    have h₁ : 2 * (m + 2) + 1 = 2 * m + 2 + 2 + 1 := by omega
    have h₂ : 2 * (m + 2) - 1 = 2 * m + 2 + 1 := by omega
    rw [characteristic, h₁, h₂] at hz ⊢
    apply hc.pow.mul_dvd
    · have h' := force (r := (X + 1) ^ (2 * m + 2 + 1)) 1 (2 * m + 2 + 2)
        (by simpa using hz) (by
          rw [map_one]
          convert hp using 2
          unfold core
          rw [pow_succ (X + 1)]
          ring) he
      simpa using h'
    · have h' := force (r := (X - 1) ^ (2 * m + 2 + 2 + 1)) (-1) (2 * m + 2)
        (by simpa [mul_comm] using hz) (by
          rw [map_neg, map_one, sub_neg_eq_add]
          convert hn using 2
          unfold core
          rw [pow_succ (X - 1)]
          ring) he
      simpa using h'
  · rintro ⟨r, rfl⟩
    rw [mul_comm, run_mul, hz]
    exact map_zero _

/-- Characterization of every rational constant - coefficient recurrence,
    including those asserted only after deleting an arbitrary prefix. -/
theorem exact_recurrence (hd : 2 ≤ q * w) (offset : ℕ) (p : ℚ[X]) :
    run p (fun n => total q w (n + offset)) = 0 ↔ characteristic (q * w) ∣ p := by
  obtain ⟨m, hm⟩ : ∃ m, q * w = m + 2 := ⟨q * w - 2, by omega⟩
  obtain ⟨A, B, hb, ha, hs⟩ := separate hm
  rw [hm]
  apply minimal
  intro t
  rw [run_shift, run_core]
  simp only [show ∀ i, t + i + offset = t + offset + i by intros; omega]
  exact period_pair hs hb ha (t + offset)

theorem exact_order (hd : 2 ≤ d) : (characteristic d).natDegree = 4 * d := by
  have hp : (X + 1 : ℚ[X]) ≠ 0 := by
    simpa using (X_sub_C_ne_zero (-1 : ℚ))
  have hn : (X - 1 : ℚ[X]) ≠ 0 := by simpa using (X_sub_C_ne_zero (1 : ℚ))
  rw [characteristic, natDegree_mul (pow_ne_zero _ hn) (pow_ne_zero _ hp),
    natDegree_pow, natDegree_pow,
    show (X - 1 : ℚ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℚ),
    show (X + 1 : ℚ[X]).natDegree = 1 by simpa using natDegree_X_add_C (1 : ℚ),
    mul_one, mul_one]
  omega

/-- A polynomial written in the binomial basis with nonzero last coefficient. -/
def ExactDegree (f : Seq) (d : ℕ) : Prop :=
  ∃ c : Seq, c d ≠ 0 ∧ ∀ t, f t = ∑ i ∈ range (d + 1), t.choose i • c i

private theorem newton (hz : run ((X - 1) ^ (d + 1)) f = 0)
    (hn : run ((X - 1) ^ d) f ≠ 0) : ExactDegree f d := by
  have h₁ : ⇑(aeval step (X - 1 : ℚ[X])) = fwdDiff 1 := by
    rw [map_sub, aeval_X, map_one]
    rfl
  simp only [run, map_pow, Module.End.pow_apply, h₁] at hz hn
  refine ⟨fun i => (fwdDiff 1)^[i] f 0, ?_, ?_⟩
  · intro h
    apply hn
    funext t
    induction t with
    | zero => exact h
    | succ t ih =>
      rw [iterate_succ_apply'] at hz
      exact (sub_eq_zero.mp (congrFun hz t)).trans ih
  · intro t
    have h := shift_eq_sum_fwdDiff_iter 1 f t 0
    rw [show (0 : ℕ) + t • 1 = t by simp] at h
    rw [h]
    rcases le_total t d with ht | ht
    · apply sum_subset (range_mono (Nat.succ_le_succ ht))
      intro i _ hi
      simp only [mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
    · symm
      apply sum_subset (range_mono (Nat.succ_le_succ ht))
      intro i _ hi
      simp only [mem_range] at hi
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ i by omega)
      have he : (fwdDiff 1)^[i] f = 0 := by
        rw [hj, add_comm, iterate_add_apply, hz]
        clear hj
        induction j with
        | zero => rfl
        | succ j ih => rw [iterate_succ_apply', ih]; funext; simp [fwdDiff]
      simp only [he, Pi.zero_apply, smul_zero]

def twist (f : Seq) : Seq := fun n => (-1) ^ n * f n

private theorem twist_twice (f : Seq) : twist (twist f) = f := by
  funext n
  simp [twist, ← mul_assoc, ← mul_pow]

private theorem twist_zero (d : ℕ) (f : Seq) :
    run ((X - 1) ^ d) (twist f) = 0 ↔ run ((X + 1) ^ d) f = 0 := by
  induction d generalizing f with
  | zero =>
    simp only [pow_zero, run, map_one, Module.End.one_apply]
    constructor
    · intro h
      rw [← twist_twice f, h]
      funext; simp [twist]
    · rintro rfl
      funext; simp [twist]
  | succ d ih =>
    have neg : run (X - 1) (twist f) = -twist (run (X + 1) f) := by
      funext t
      simp only [run, map_sub, aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply,
        Pi.sub_apply, map_add, LinearMap.add_apply, Pi.neg_apply]
      change twist f (t + 1) - twist f t = -((-1 : ℚ) ^ t * (f (t + 1) + f t))
      unfold twist
      rw [pow_succ]
      ring
    rw [pow_succ, pow_succ, run_mul, run_mul, neg]
    have hn (p : ℚ[X]) (x : Seq) : run p (-x) = -run p x := map_neg _ _
    rw [hn, neg_eq_zero, ih]

private theorem project {x y u v : ℚ[X]} (hc : IsCoprime x y)
    (hz : run (x * y) f = 0) (hn : run (u * y) f ≠ 0) (hm : run (v * x) f ≠ 0) :
    ∃ g h : Seq, f = g + h ∧ run x g = 0 ∧ run u g ≠ 0 ∧ run y h = 0 ∧ run v h ≠ 0 := by
  obtain ⟨a, b, he⟩ := hc
  let g := run (b * y) f
  let h := run (a * x) f
  have eq : f = g + h := by
    have e := congrArg (fun p => run p f) he
    simpa only [run, map_add, LinearMap.add_apply, map_one, Module.End.one_apply, add_comm,
      g, h] using e.symm
  have hg : run x g = 0 := by
    unfold g
    rw [← run_mul, show x * (b * y) = b * (x * y) by ring, run_mul, hz]
    exact map_zero _
  have hh : run y h = 0 := by
    unfold h
    rw [← run_mul, show y * (a * x) = a * (x * y) by ring, run_mul, hz]
    exact map_zero _
  have kill (p r : ℚ[X]) (s t : Seq) (hs : run p s = 0) (ht : run r t = 0) :
      run (p * r) (s + t) = 0 := by
    rw [show run (p * r) (s + t) = run (r * p) s + run (p * r) t by
      rw [mul_comm r p]; exact map_add (aeval step (p * r)) _ _, run_mul, run_mul, hs, ht]
    simp [run]
  refine ⟨g, h, eq, hg, ?_, hh, ?_⟩
  · intro hu
    apply hn
    rw [eq]
    exact kill u y g h hu hh
  · intro hv
    apply hm
    rw [eq, add_comm]
    exact kill v x h g hv hg

/-- The two exact degrees in the decomposition by parity. -/
theorem quasipolynomial (hd : 2 ≤ q * w) :
    ∃ g v : Seq, total q w = g + twist v ∧
      ExactDegree g (2 * (q * w)) ∧ ExactDegree v (2 * (q * w) - 2) := by
  obtain ⟨m, he⟩ : ∃ m, q * w = m + 2 := ⟨q * w - 2, by omega⟩
  obtain ⟨A, B, hb, ha, hs⟩ := separate he
  obtain ⟨hz, hp, hn⟩ := criteria m (total q w) (by
    intro t
    rw [run_core]
    exact period_pair hs hb ha t)
  have hc : IsCoprime (X - 1 : ℚ[X]) (X + 1) := by
    simpa using (isCoprime_X_sub_C_of_isUnit_sub (a := (1 : ℚ)) (b := -1)
      (by norm_num))
  rw [characteristic, show 2 * (m + 2) + 1 = 2 * m + 2 + 2 + 1 by omega,
    show 2 * (m + 2) - 1 = 2 * m + 2 + 1 by omega] at hz
  have h₁ : (X - 1 : ℚ[X]) ^ (2 * m + 2 + 2) * (X + 1) ^ (2 * m + 2 + 1) = (X + 1) * core m := by
    rw [core, pow_succ (X + 1)]
    ring
  have h₂ : (X + 1 : ℚ[X]) ^ (2 * m + 2) * (X - 1) ^ (2 * m + 2 + 2 + 1) = (X - 1) * core m := by
    rw [core, pow_succ (X - 1)]
    ring
  rw [← h₁] at hp
  rw [← h₂] at hn
  obtain ⟨g, v, eq, hg, hg', hv, hv'⟩ := project hc.pow hz hp hn
  rw [he, show 2 * (m + 2) = 2 * m + 2 + 2 by omega, Nat.add_sub_cancel]
  exact ⟨g, twist v, by rwa [twist_twice], newton hg hg',
    newton ((twist_zero _ _).mpr hv) (mt (twist_zero _ _).mp hv')⟩

/-- Hardin's A250443, with width k + 1. A row offset of one gives the
    indexing by n used there. Every later tail has the same minimal order. -/
theorem hardin (k : ℕ) (hk : 1 ≤ k) (offset : ℕ) :
    (characteristic (2 * (k + 1))).natDegree = 8 * k + 8 ∧
    (∀ p : ℚ[X], run p (fun n => total 2 (k + 1) (n + offset)) = 0 ↔
      characteristic (2 * (k + 1)) ∣ p) ∧
    ∃ g v : Seq, total 2 (k + 1) = g + twist v ∧
      ExactDegree g (4 * k + 4) ∧ ExactDegree v (4 * k + 2) := by
  have hd : 2 ≤ 2 * (k + 1) := by omega
  refine ⟨by rw [exact_order hd]; omega, exact_recurrence hd offset, ?_⟩
  have h := quasipolynomial (q := 2) (w := k + 1) hd
  rwa [show 2 * (2 * (k + 1)) = 4 * k + 4 by omega,
    show 4 * k + 4 - 2 = 4 * k + 2 by omega] at h

end ParityRows
