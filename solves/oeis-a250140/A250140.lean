import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ChainOfFn
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A recurrence for all alphabets in Hardin's A250140

Count continuations at the current median m. A smaller letter is
indistinguishable from any other smaller letter. A larger letter is
summed over its exact possible values. The two sums over new medians
are entrance terms from higher levels of a triangular recurrence.
-/

noncomputable section

namespace MedianWalk

open Finset Polynomial

abbrev Seq := ℕ → ℤ

def med (a b c : ℕ) := max (min a b) (min (max a b) c)

/-- The number of legal t-letter continuations of a,b with median floor m. -/
def ways (k m a b : ℕ) : Seq
  | 0 => 1
  | t + 1 => ∑ c ∈ range (k + 1),
      if m ≤ med a b c then ways k (med a b c) b c t else 0

variable {k m a b c : ℕ}

/-- The floor can only rise, so the exact values below it are immaterial. -/
private theorem low_eq {a' b' : ℕ} (ha : a = a' ∨ a < m ∧ a' < m)
    (hb : b = b' ∨ b < m ∧ b' < m) : ways k m a b = ways k m a' b' := by
  funext t
  induction t generalizing m a a' b b' with
  | zero => rfl
  | succ t ih =>
    rw [ways, ways]
    apply sum_congr rfl
    intro c _
    by_cases h : m ≤ med a b c
    · have eq : med a b c = med a' b' c := by unfold med at *; omega
      rw [← eq, if_pos h, if_pos h]
      exact ih (by omega) (.inl rfl)
    · have h' : ¬ m ≤ med a' b' c := by unfold med at *; omega
      rw [if_neg h, if_neg h']

abbrev later (k m : ℕ) := Ico (m + 1) (k + 1)

def leq (k m : ℕ) := ways k m 0 m
def lhi (k m : ℕ) : Seq := ∑ i ∈ later k m, ways k m 0 i
def eql (k m : ℕ) := ways k m m 0
def eqeq (k m : ℕ) := ways k m m m
def eqh (k m : ℕ) : Seq := ∑ i ∈ later k m, ways k m m i
def hil (k m : ℕ) : Seq := ∑ i ∈ later k m, ways k m i 0
def hie (k m : ℕ) : Seq := ∑ i ∈ later k m, ways k m i m

/-- Sum with each pair's own minimum as the floor. -/
def entry (k m : ℕ) : Seq :=
  ∑ i ∈ Ico m (k + 1), ∑ j ∈ Ico m (k + 1), ways k (min i j) i j

/-- Same choice of a new median, with a low symbol retained in the suffix. -/
def carry (k m : ℕ) : Seq :=
  ∑ i ∈ Ico m (k + 1), ∑ j ∈ Ico m (k + 1), ways k (min i j) 0 j

def total (k : ℕ) := entry k 0

private theorem peel (hm : m ≤ k) (f : ℕ → ℕ → Seq) :
    (∑ i ∈ Ico m (k + 1), ∑ j ∈ Ico m (k + 1), f i j) =
      f m m + (∑ j ∈ later k m, f m j) + (∑ i ∈ later k m, f i m) +
      ∑ i ∈ later k m, ∑ j ∈ later k m, f i j := by
  have ht : m < k + 1 := by omega
  rw [sum_eq_sum_Ico_succ_bot ht]
  simp_rw [sum_eq_sum_Ico_succ_bot ht]
  rw [sum_add_distrib, ← add_assoc]

theorem entry_step (hm : m ≤ k) :
    entry k m = eqeq k m + eqh k m + hie k m + entry k (m + 1) := by
  unfold entry
  rw [peel hm]
  have hs (i) (hi : i ∈ later k m) : m ≤ i := by have := mem_Ico.mp hi; omega
  congr 2
  · unfold eqeq eqh
    rw [min_self]
    congr 1
    exact sum_congr rfl fun i h => by rw [min_eq_left (hs i h)]
  · exact sum_congr rfl fun i h => by rw [min_eq_right (hs i h)]

theorem carry_step (hm : m ≤ k) :
    carry k m = leq k m + lhi k m + (k - m) • leq k m + carry k (m + 1) := by
  unfold carry
  rw [peel hm]
  have hs (i) (hi : i ∈ later k m) : m ≤ i := by have := mem_Ico.mp hi; omega
  congr 2
  · unfold leq lhi
    rw [min_self]
    congr 1
    exact sum_congr rfl fun i h => by rw [min_eq_left (hs i h)]
  · have hl : (later k m).card = k - m := by simp [later]
    rw [← hl, ← sum_const]
    exact sum_congr rfl fun i h => by rw [min_eq_right (hs i h)]; rfl

def step : Module.End ℤ Seq where
  toFun f t := f (t + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def move (k m a b c : ℕ) : Seq :=
  if m ≤ med a b c then ways k (med a b c) b c else 0

private theorem split (hm : m ≤ k) (lo : Seq) (hi : ℕ → Seq)
    (hl : ∀ c < m, move k m a b c = lo)
    (he : move k m a b m = ways k m b m)
    (hh : ∀ c > m, move k m a b c = hi c) :
    step (ways k m a b) = m • lo + ways k m b m + ∑ c ∈ later k m, hi c := by
  have h : step (ways k m a b) = ∑ c ∈ range (k + 1), move k m a b c := by
    funext t
    change ways k m a b (t + 1) = _
    rw [ways, sum_apply]
    apply sum_congr rfl
    intro i _
    unfold move
    split <;> rfl
  rw [h, ← sum_range_add_sum_Ico _ (Nat.succ_le_succ hm), sum_range_succ, he]
  have h₁ : (∑ i ∈ range m, move k m a b i) = ∑ _i ∈ range m, lo :=
    sum_congr rfl fun i hi => hl i (mem_range.mp hi)
  rw [h₁, sum_const, card_range]
  exact congrArg (_ + ·) (sum_congr rfl fun i u => hh i (mem_Ico.mp u).1)

private theorem low_step (hm : m ≤ k) (ha : a ≤ m) (hb : b ≤ m) (h : m ≤ max a b) :
    step (ways k m a b) =
      m • (if a = m ∧ b = m then eql k m else 0) +
      ways k m b m + ∑ j ∈ later k m, ways k m b j := by
  apply split hm
  · intro j hj
    unfold move
    split_ifs with h₁ h₂ h₂
    · have he : med a b j = m := by unfold med at *; omega
      rw [he]
      exact low_eq (by omega) (by omega)
    all_goals first | rfl | unfold med at *; omega
  · simp [move, show med a b m = m by unfold med; omega]
  · intro j hj
    simp [move, show med a b j = m by unfold med; omega]

private theorem high_right (hm : m ≤ k) (ha : a ≤ m) (hb : m < b) :
    step (ways k m a b) =
      m • (if a = m then ways k m b 0 else 0) + ways k m b m +
        ∑ j ∈ later k m, ways k (min b j) b j := by
  apply split hm
  · intro j hj
    unfold move
    split_ifs with h₁ h₂ h₂
    · have he : med a b j = m := by unfold med at *; omega
      rw [he]
      exact low_eq (.inl rfl) (by omega)
    all_goals first | rfl | unfold med at *; omega
  · simp [move, show med a b m = m by unfold med; omega]
  · intro j hj
    rw [move, show med a b j = min b j by unfold med; omega, if_pos (by omega)]

private theorem high_left (hm : m ≤ k) (ha : m < a) (hb : b ≤ m) :
    step (ways k m a b) =
      m • (if b = m then eql k m else 0) + ways k m b m +
        ∑ j ∈ later k m, ways k (min a j) 0 j := by
  apply split hm
  · intro j hj
    unfold move
    split_ifs with h₁ h₂ h₂
    · have he : med a b j = m := by unfold med at *; omega
      rw [he]
      exact low_eq (by omega) (by omega)
    all_goals first | rfl | unfold med at *; omega
  · simp [move, show med a b m = m by unfold med; omega]
  · intro j hj
    rw [move, show med a b j = min a j by unfold med; omega, if_pos (by omega)]
    exact low_eq (by omega) (.inl rfl)

private theorem a_step (hm : m ≤ k) (hp : 0 < m) :
    step (leq k m) = eqeq k m + eqh k m := by
  unfold leq
  rw [low_step hm (Nat.zero_le m) le_rfl (by omega), if_neg (by omega), smul_zero, zero_add]
  rfl

private theorem c_step (hm : m ≤ k) (hp : 0 < m) :
    step (eql k m) = leq k m + lhi k m := by
  unfold eql
  rw [low_step hm le_rfl (Nat.zero_le m) (by omega), if_neg (by omega), smul_zero, zero_add]
  rfl

private theorem d_step (hm : m ≤ k) :
    step (eqeq k m) = m • eql k m + eqeq k m + eqh k m := by
  unfold eqeq
  rw [low_step hm le_rfl le_rfl (by omega), if_pos (by simp)]
  rfl

private theorem b_step (hm : m ≤ k) (hp : 0 < m) :
    step (lhi k m) = hie k m + entry k (m + 1) := by
  unfold lhi hie entry
  rw [map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have ht : m < i := (mem_Ico.mp hi).1
  rw [high_right hm (Nat.zero_le _) ht, if_neg (by omega), smul_zero, zero_add]

private theorem e_step (hm : m ≤ k) :
    step (eqh k m) = m • hil k m + hie k m + entry k (m + 1) := by
  unfold eqh hil hie entry
  rw [map_sum, smul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have ht : m < i := (mem_Ico.mp hi).1
  rw [high_right hm le_rfl ht, if_pos rfl]

private theorem f_step (hm : m ≤ k) (hp : 0 < m) :
    step (hil k m) = (k - m) • leq k m + carry k (m + 1) := by
  have hl : (later k m).card = k - m := by simp [later]
  unfold hil leq carry
  rw [map_sum, ← hl, ← sum_const, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have ht : m < i := (mem_Ico.mp hi).1
  rw [high_left hm ht (Nat.zero_le _), if_neg (by omega), smul_zero, zero_add]

private theorem g_step (hm : m ≤ k) :
    step (hie k m) = (k - m) • (m • eql k m + eqeq k m) + carry k (m + 1) := by
  have hl : (later k m).card = k - m := by simp [later]
  unfold hie eqeq carry
  rw [map_sum, ← hl, ← sum_const, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have ht : m < i := (mem_Ico.mp hi).1
  rw [high_left hm ht le_rfl, if_pos rfl]

def endBlock (k : ℕ) : ℤ[X] := X ^ 3 - X ^ 2 - C (k : ℤ)

def block (l r : ℕ) : ℤ[X] :=
  let p := (l : ℤ) * r
  X ^ 7 - X ^ 6 - C (2 * p + l + r) * X ^ 4 -
    C p * X ^ 3 - C p * X ^ 2 + C (p ^ 2) * X + C (p ^ 2)

abbrev act (p : ℤ[X]) : Module.End ℤ Seq := aeval step p

private theorem pow_value (f : Seq) (n t : ℕ) : (step ^ n) f t = f (t + n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih]; rfl

private theorem const_value (a : ℤ) (f : Seq) (t : ℕ) :
    (algebraMap ℤ (Module.End ℤ Seq) a) f t = a * f t := by
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
    Pi.smul_apply, smul_eq_mul]

private theorem end_value (f : Seq) (k t : ℕ) :
    act (endBlock k) f t = f (t + 3) - f (t + 2) - k * f t := by
  simp only [act, endBlock, map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply,
    Pi.sub_apply, pow_value, const_value]

private theorem value (f : Seq) (l r t : ℕ) :
    act (block l r) f t =
      f (t + 7) - f (t + 6) - (2 * (l : ℤ) * r + l + r) * f (t + 4) -
      l * (r : ℤ) * f (t + 3) - l * (r : ℤ) * f (t + 2) +
      ((l : ℤ) * r) ^ 2 * f (t + 1) + ((l : ℤ) * r) ^ 2 * f t := by
  simp only [act, block, map_add (aeval (R := ℤ) step), map_sub (aeval (R := ℤ) step), map_mul (aeval (R := ℤ) step),
    map_pow (aeval (R := ℤ) step), aeval_X, aeval_C,
    LinearMap.sub_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply,
    Module.End.mul_apply, pow_value, const_value, mul_assoc]
  rfl

private theorem act_step (p : ℤ[X]) (f : Seq) : act p (step f) = step (act p f) := by
  have h := congrArg (aeval (R := ℤ) step) (mul_comm p X)
  rw [map_mul, map_mul, aeval_X] at h
  exact DFunLike.congr_fun h f

private theorem point {f g : Seq} (h : step f = g) (t : ℕ) : f (t + 1) = g t :=
  congrFun h t

set_option maxHeartbeats 1600000 in
private theorem seven (l r : ℕ) (Le Lh El Ee Eh Hl He : Seq)
    (ha : step Le = Ee + Eh)
    (hb : step Lh = He)
    (hd : step El = Le + Lh)
    (he : step Ee = l • El + Ee + Eh)
    (hf : step Eh = l • Hl + He)
    (hg : step Hl = r • Le)
    (hh : step He = r • (l • El + Ee)) :
    act (block l r) Le = 0 ∧ act (block l r) Lh = 0 ∧ act (block l r) Ee = 0 ∧
    act (block l r) Eh = 0 ∧ act (block l r) He = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext t <;>
    simp only [value, point ha, point hb, point hd, point he, point hf, point hg, point hh,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply] <;> simp only [nsmul_eq_mul] <;> ring

private theorem act_mul (p r : ℤ[X]) (f : Seq) : act (p * r) f = act p (act r f) := by
  rw [act, map_mul, Module.End.mul_apply]

private theorem interior {p : ℤ[X]} (hm : m ≤ k) (hp : 0 < m)
    (hu : act p (entry k (m + 1)) = 0) (hv : act p (carry k (m + 1)) = 0) :
    act (block m (k - m) * p) (entry k m) = 0 ∧
    act (block m (k - m) * p) (carry k m) = 0 := by
  have h := seven m (k - m) (act p (leq k m)) (act p (lhi k m)) (act p (eql k m))
    (act p (eqeq k m)) (act p (eqh k m)) (act p (hil k m)) (act p (hie k m))
    (by rw [← act_step, a_step hm hp, map_add])
    (by rw [← act_step, b_step hm hp, map_add, hu, add_zero])
    (by rw [← act_step, c_step hm hp, map_add])
    (by rw [← act_step, d_step hm, map_add, map_add, map_nsmul])
    (by rw [← act_step, e_step hm, map_add, hu, add_zero, map_add, map_nsmul])
    (by rw [← act_step, f_step hm hp, map_add, hv, add_zero, map_nsmul])
    (by rw [← act_step, g_step hm, map_add, hv, add_zero, map_nsmul, map_add, map_nsmul])
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  rw [act_mul, act_mul, entry_step hm, carry_step hm]
  simp only [map_add, map_nsmul, hu, hv, h₁, h₂, h₃, h₄, h₅, smul_zero, add_zero,
    and_self]

private theorem upper (k : ℕ) (hk : 0 < k) :
    act (endBlock k) (entry k k) = 0 ∧ act (endBlock k) (carry k k) = 0 := by
  have ha := a_step (le_refl k) hk
  have hc := c_step (le_refl k) hk
  have hd := d_step (le_refl k)
  have he : eqh k k = 0 := by simp [eqh, later]
  have hb : lhi k k = 0 := by simp [lhi, later]
  rw [he, add_zero] at ha hd
  rw [hb, add_zero] at hc
  have h₁ : entry k k = eqeq k k := by simp [entry, eqeq]
  have h₂ : carry k k = leq k k := by simp [carry, leq]
  rw [h₁, h₂]
  constructor <;> funext t <;>
    simp only [end_value, point ha, point hc, point hd, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply] <;> simp only [nsmul_eq_mul] <;> ring

private theorem bottom {p : ℤ[X]} (hu : act p (entry k 1) = 0) (hv : act p (carry k 1) = 0) :
    act (endBlock k * p) (entry k 0) = 0 := by
  have hd : step (act p (eqeq k 0)) = act p (eqeq k 0) + act p (eqh k 0) := by
    rw [← act_step, d_step (Nat.zero_le k), zero_smul, zero_add, map_add]
  have he : step (act p (eqh k 0)) = act p (hie k 0) := by
    rw [← act_step, e_step (Nat.zero_le k), zero_smul, zero_add, map_add, hu, add_zero]
  have hg : step (act p (hie k 0)) = k • act p (eqeq k 0) := by
    rw [← act_step, g_step (Nat.zero_le k), zero_smul, zero_add, map_add, hv, add_zero,
      Nat.sub_zero, map_nsmul]
  have h : act p (entry k 0) = act p (eqeq k 0) + act p (eqh k 0) + act p (hie k 0) := by
    rw [entry_step (Nat.zero_le k), map_add, hu, add_zero, map_add, map_add]
  rw [act_mul, h]
  funext t
  simp only [end_value, point hd, point he, point hg, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
  simp only [nsmul_eq_mul]
  ring

/-- Starting with the top level, eliminate r further median levels. -/
def strip (k : ℕ) : ℕ → ℤ[X]
  | 0 => endBlock k
  | r + 1 => block (k - (r + 1)) (r + 1) * strip k r

def characteristic (k : ℕ) := endBlock k * strip k (k - 1)

private theorem strip_works {r : ℕ} (hr : r < k) :
    act (strip k r) (entry k (k - r)) = 0 ∧ act (strip k r) (carry k (k - r)) = 0 := by
  induction r with
  | zero => exact upper k hr
  | succ r ih =>
    obtain ⟨hu, hv⟩ := ih (by omega)
    rw [show k - r = k - (r + 1) + 1 by omega] at hu hv
    have h := interior (m := k - (r + 1)) (by omega) (by omega) hu hv
    rwa [show k - (k - (r + 1)) = r + 1 by omega] at h

theorem recurrence (hk : 0 < k) : act (characteristic k) (total k) = 0 := by
  obtain ⟨hu, hv⟩ := strip_works (k := k) (r := k - 1) (by omega)
  rw [show k - (k - 1) = 1 by omega] at hu hv
  exact bottom hu hv

private def Order (f : ℤ[X]) (d : ℕ) :=
  f.Monic ∧ f.natDegree = d ∧ f.eval 0 ≠ 0

private theorem Order.mul {p r : ℤ[X]} {d e : ℕ} (hp : Order p d) (hr : Order r e) :
    Order (p * r) (d + e) :=
  ⟨hp.1.mul hr.1, by rw [natDegree_mul hp.1.ne_zero hr.1.ne_zero, hp.2.1, hr.2.1],
    by rw [eval_mul]; exact mul_ne_zero hp.2.2 hr.2.2⟩

private theorem endpoint_order (hk : 0 < k) : Order (endBlock k) 3 := by
  unfold Order endBlock
  refine ⟨by monicity!, by compute_degree!, ?_⟩
  simp [hk.ne']

private theorem inner_order {l r : ℕ} (hl : 0 < l) (hr : 0 < r) : Order (block l r) 7 := by
  unfold Order block
  dsimp only
  refine ⟨by monicity!, by compute_degree!, ?_⟩
  simp [hl.ne', hr.ne']

private theorem strip_order {r : ℕ} (hr : r < k) : Order (strip k r) (3 + 7 * r) := by
  induction r with
  | zero => exact endpoint_order hr
  | succ r ih =>
    rw [strip, show 3 + 7 * (r + 1) = 7 + (3 + 7 * r) by omega]
    exact (inner_order (by omega) (by omega)).mul (ih (by omega))

theorem order (hk : 0 < k) :
    (characteristic k).Monic ∧ (characteristic k).natDegree = 7 * k - 1 ∧
    (characteristic k).eval 0 ≠ 0 := by
  have h := (endpoint_order hk).mul (strip_order (k := k) (r := k - 1) (by omega))
  rwa [show 3 + (3 + 7 * (k - 1)) = 7 * k - 1 by omega] at h

/-! ## Bridge to the literal words -/

open scoped Classical

def medians {u : ℕ} (a b : ℕ) : List (Fin u) → List ℕ
  | [] => []
  | c :: s => med a b c :: medians b c s

private theorem sum_letters (k : ℕ) (t : ℕ)
    (f : (Fin (t + 1) → Fin (k + 1)) → ℤ) :
    (∑ x, f x) = ∑ a, ∑ y, f (Fin.cons a y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t + 1) => Fin (k + 1))) f,
    Fintype.sum_prod_type]
  rfl

private theorem ways_count (k m a b t : ℕ) :
    ways k m a b t =
      ∑ x : Fin t → Fin (k + 1),
        if (m :: medians a b (List.ofFn x)).IsChain (· ≤ ·) then 1 else 0 := by
  induction t generalizing m a b with
  | zero => simp [ways, medians]
  | succ t ih =>
    rw [ways, sum_letters, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [List.ofFn_cons, medians, List.isChain_cons_cons]
    by_cases he : m ≤ med a b i
    · simpa [he] using ih (med a b i) b i
    · simp [he]

def valid {t u : ℕ} (x : Fin (t + 2) → Fin u) : Prop :=
  (medians (x 0) (x (Fin.succ 0)) (List.ofFn (fun i : Fin t => x i.succ.succ))).IsChain (· ≤ ·)

def wordCount (k : ℕ) : Seq :=
  fun t => Nat.card {x : Fin (t + 2) → Fin (k + 1) // valid x}

theorem total_eq (k : ℕ) : total k = wordCount k := by
  funext t
  unfold total entry wordCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole, sum_letters]
  simp_rw [sum_letters k t, sum_apply]
  rw [← range_eq_Ico, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro a _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro b _
  rw [ways_count]
  apply sum_congr rfl
  intro x _
  have h (s : List (Fin (k + 1))) :
      (min a.val b.val :: medians a.val b.val s).IsChain (· ≤ ·) ↔
        (medians a.val b.val s).IsChain (· ≤ ·) := by
    cases s with
    | nil => simp [medians]
    | cons c s =>
      rw [medians, List.isChain_cons_cons, and_iff_right]
      exact le_max_left _ _
  simp [valid, h]

/-- Hardin's order claim. The polynomial is monic with nonzero constant,
    and the identity holds from the first term without a transient. -/
theorem hardin (hk : 0 < k) :
    (characteristic k).Monic ∧ (characteristic k).natDegree = 7 * k - 1 ∧
    (characteristic k).eval 0 ≠ 0 ∧ act (characteristic k) (wordCount k) = 0 :=
  ⟨(order hk).1, (order hk).2.1, (order hk).2.2, by rw [← total_eq]; exact recurrence hk⟩

/-! ## Counting by the number of distinct letters -/

variable {d u t : ℕ}

private theorem mono_index : Monotone (@Fin.val d) := fun _ _ h => h

private theorem med_order (e : Fin d ↪o Fin u) (a b c : Fin d) :
    med (e a) (e b) (e c) = (e (max (min a b) (min (max a b) c))).val := by
  simp only [e.monotone.map_max, e.monotone.map_min, med, mono_index.map_max, mono_index.map_min]

private theorem chain_rename (e : Fin d ↪o Fin u) (a b : Fin d) (l : List (Fin d)) :
    (medians (e a) (e b) (l.map e)).IsChain (· ≤ ·) ↔
      (medians a b l).IsChain (· ≤ ·) := by
  induction l generalizing a b with
  | nil => simp [medians]
  | cons c s ih =>
    cases s with
    | nil => simp [medians]
    | cons z s =>
      have h := ih b c
      simp only [List.map_cons, medians] at h
      simp only [List.map_cons, medians, List.isChain_cons_cons]
      apply and_congr _ h
      rw [med_order, med_order, ← Fin.le_def, e.le_iff_le, Fin.le_def]
      simp only [med, mono_index.map_max, mono_index.map_min]

private theorem valid_rename (e : Fin d ↪o Fin u) (x : Fin (t + 2) → Fin d) :
    valid (e ∘ x) ↔ valid x := by
  have h := chain_rename e (x 0) (x (Fin.succ 0)) (List.ofFn (fun i : Fin t => x i.succ.succ))
  rw [List.map_ofFn] at h
  exact h

def packed (t d : ℕ) : ℕ :=
  #{x : Fin (t + 2) → Fin d | valid x ∧ Function.Surjective x}

private theorem same_support (s : Finset (Fin u)) (t : ℕ) :
    #{x : Fin (t + 2) → Fin u | valid x ∧ univ.image x = s} = packed t s.card := by
  let e := s.orderEmbOfFin rfl
  have h (i) : e i ∈ s := s.orderEmbOfFin_mem rfl i
  symm
  refine card_bij (fun x _ => e ∘ x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hv, hs⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, (valid_rename e x).mpr hv, ?_⟩
    ext y
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact h _
    · intro hy
      obtain ⟨j, rfl⟩ : y ∈ Set.range e := by
        rw [show Set.range e = ↑s from s.range_orderEmbOfFin rfl]
        exact hy
      obtain ⟨i, hi⟩ := hs j
      exact ⟨i, congrArg e hi⟩
  · intro x _ y _ hxy
    exact funext fun i => e.injective (congrFun hxy i)
  · intro y hy
    obtain ⟨hv, hs⟩ := (mem_filter.mp hy).2
    have hx (i) : ∃ j, e j = y i := by
      change y i ∈ Set.range e
      rw [show Set.range e = ↑s from s.range_orderEmbOfFin rfl, ← hs]
      exact mem_image_of_mem y (mem_univ i)
    choose x he using hx
    have heq : e ∘ x = y := funext he
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, (valid_rename e x).mp (heq.symm ▸ hv), ?_⟩, heq⟩
    intro j
    obtain ⟨i, _, hi⟩ := mem_image.mp (show e j ∈ univ.image y by rw [hs]; exact h j)
    exact ⟨i, e.injective ((he i).trans hi)⟩

/-- The row expansion in the binomial basis. -/
theorem row (k t : ℕ) :
    wordCount k t = ((∑ d ∈ range (t + 3), (k + 1).choose d * packed t d : ℕ) : ℤ) := by
  unfold wordCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones]
  congr 1
  let V : Finset (Fin (t + 2) → Fin (k + 1)) := univ.filter valid
  have small (x : Fin (t + 2) → Fin (k + 1)) (_ : x ∈ V) :
      (univ.image x).card ∈ range (t + 3) := by
    have h := card_image_le (f := x) (s := univ)
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using h) :
      (univ.image x).card < t + 3)
  rw [← sum_fiberwise_of_maps_to (s := V) (t := range (t + 3))
    (g := fun x => (univ.image x).card) small]
  apply sum_congr rfl
  intro d _
  have sizes (x : Fin (t + 2) → Fin (k + 1))
      (hx : x ∈ V.filter (fun x => (univ.image x).card = d)) :
      univ.image x ∈ powersetCard d univ := by
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
  rw [← sum_fiberwise_of_maps_to (s := V.filter (fun x => (univ.image x).card = d))
    (t := powersetCard d univ) (g := fun x => univ.image x) sizes]
  calc
    _ = ∑ _s ∈ powersetCard d (univ : Finset (Fin (k + 1))), packed t d := by
      apply sum_congr rfl
      intro s hs
      have eq := (mem_powersetCard.mp hs).2
      have red (x : Fin (t + 2) → Fin (k + 1)) :
          (valid x ∧ (univ.image x).card = d) ∧ univ.image x = s ↔
            valid x ∧ univ.image x = s :=
        ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ eq⟩, h.2⟩⟩
      simp only [V, filter_filter, red, sum_const, smul_eq_mul, mul_one, same_support, eq]
    _ = _ := by simp [card_powersetCard]

private theorem increasing (a b : ℕ) (s : List (Fin u)) (hab : a ≤ b)
    (hs : (b :: s.map Fin.val).IsChain (· ≤ ·)) :
    (a :: medians a b s).IsChain (· ≤ ·) := by
  induction s generalizing a b with
  | nil => simp [medians]
  | cons c s ih =>
    rw [List.map_cons, List.isChain_cons_cons] at hs
    have eq : med a b c = b := by unfold med; have := hs.1; omega
    rw [medians, eq, List.isChain_cons_cons]
    exact ⟨hab, ih b c hs.1 hs.2⟩

/-- The increasing permutation witnesses the top term, hence the row
    polynomial has degree exactly t+2. -/
theorem top_pos (t : ℕ) : 0 < packed t (t + 2) := by
  refine card_pos.mpr ⟨id, mem_filter.mpr ⟨mem_univ _, ?_, Function.surjective_id⟩⟩
  let s := List.ofFn fun i : Fin t => i.succ.succ
  have h : (1 :: s.map Fin.val).IsChain (· ≤ ·) := by
    have eq : 1 :: s.map Fin.val = List.ofFn (fun i : Fin (t + 1) => i.val + 1) := by
      unfold s
      rw [List.map_ofFn, List.ofFn_succ]
      rfl
    rw [eq, List.isChain_ofFn]
    intro i _
    exact Nat.le_succ _
  exact (increasing 0 1 s (by decide) h).tail

end MedianWalk
