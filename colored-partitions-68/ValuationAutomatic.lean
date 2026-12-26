module

public import DigitMatrices
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.Data.Set.Finite.Range

@[expose] public section

namespace CompositePartitions

private theorem powerDividesIffValuation {p k n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity hp hn

open PowerSeries

/-- The subsequences obtained by fixing a finite string of least significant digits. -/
def digitKernel {α : Type} (k : ℕ) (f : ℕ → α) : Set (ℕ → α) :=
  {g | ∃ e r : ℕ, r < k ^ e ∧ g = fun n => f (k ^ e * n + r)}

/-- A finite automaton with output, reading `Nat.digits` from the least significant end. -/
def DigitAutomatic {α : Type} (k : ℕ) (f : ℕ → α) : Prop :=
  ∃ (State : Type), Finite State ∧
    ∃ (initial : State) (step : State → ℕ → State) (output : State → α),
      ∀ n, output ((Nat.digits k n).foldl step initial) = f n

private theorem kernel_step {α : Type} {k : ℕ} {f g : ℕ → α}
    (hg : g ∈ digitKernel k f) {d : ℕ} (hd : d < k) :
    (fun n => g (k * n + d)) ∈ digitKernel k f := by
  obtain ⟨e, r, hr, rfl⟩ := hg
  refine ⟨e + 1, k ^ e * d + r, ?_, ?_⟩
  · calc
      _ < k ^ e * d + k ^ e := Nat.add_lt_add_left hr _
      _ = k ^ e * (d + 1) := by rw [Nat.mul_succ]
      _ ≤ k ^ (e + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hd
  · funext n
    apply congrArg f
    rw [pow_succ]
    ring

theorem automatic_of_finite_kernel {α : Type} {k : ℕ} (hk : 2 ≤ k) {f : ℕ → α}
    (hf : (digitKernel k f).Finite) : DigitAutomatic k f := by
  let State := ↥(digitKernel k f)
  let initial : State := ⟨f, ⟨0, 0, by simp, by simp⟩⟩
  let step (s : State) (d : ℕ) : State :=
    if hd : d < k then ⟨_, kernel_step s.property hd⟩ else s
  let output (s : State) := s.val 0
  refine ⟨State, hf, initial, step, output, ?_⟩
  have read (n : ℕ) (s : State) : output ((Nat.digits k n).foldl step s) = s.val n := by
    induction n using Nat.strong_induction_on generalizing s with
    | ind n ih =>
      by_cases hn : n = 0
      · simp [hn, output]
      have hn' := Nat.pos_of_ne_zero hn
      rw [Nat.digits_def' (by omega) hn', List.foldl_cons,
        ih _ (Nat.div_lt_self hn' (by omega))]
      simp only [step, dif_pos (Nat.mod_lt _ (by omega : 0 < k)), Nat.div_add_mod]
  exact fun n => read n initial

private theorem finite_kernel_map {α β : Type} {k : ℕ} {f : ℕ → α}
    (hf : (digitKernel k f).Finite) (out : α → β) :
    (digitKernel k (out ∘ f)).Finite := by
  apply (hf.image (fun g => out ∘ g)).subset
  rintro g ⟨e, r, hr, rfl⟩
  exact ⟨_, ⟨e, r, hr, rfl⟩, rfl⟩

/-- A finite kernel at base `p^a` gives a finite kernel at base `p`. -/
theorem finite_kernel_of_power {α : Type} {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    {f : ℕ → α} (hf : (digitKernel (p ^ a) f).Finite) : (digitKernel p f).Finite := by
  let State := Fin a × Fin (p ^ a) × ↥(digitKernel (p ^ a) f)
  have : Finite ↥(digitKernel (p ^ a) f) := hf
  let act (s : State) : ℕ → α := fun n => s.2.2.val (p ^ s.1.val * n + s.2.1.val)
  apply (Set.finite_range act).subset
  rintro g ⟨e, r, hr, rfl⟩
  let q := e / a
  let s := e % a
  let base := (p ^ a) ^ q
  have hb : 0 < base := pow_pos (pow_pos (by omega) _) _
  have hs : s < a := Nat.mod_lt _ ha
  have he : p ^ e = base * p ^ s := by
    change p ^ e = (p ^ a) ^ (e / a) * p ^ (e % a)
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hd : r / base < p ^ a := by
    have hd' : r / base < p ^ s := Nat.div_lt_of_lt_mul (by simpa [he, mul_comm] using hr)
    exact hd'.trans (pow_lt_pow_right₀ (by omega : 1 < p) hs)
  refine ⟨⟨⟨s, hs⟩, ⟨r / base, hd⟩, ⟨_, ⟨q, r % base, Nat.mod_lt _ hb, rfl⟩⟩⟩, ?_⟩
  funext n
  change f (base * (p ^ s * n + r / base) + r % base) = f (p ^ e * n + r)
  rw [he, mul_add, ← mul_assoc, add_assoc, Nat.div_add_mod]

/-- Every fixed residue of the source sequence modulo `k^r` has a finite `k`-kernel. -/
theorem source_residue_finite_kernel (k m r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    (digitKernel k (fun n => (count k hk m n : ZMod (k ^ r)))).Finite := by
  let R := ZMod (k ^ r)
  have : NeZero (k ^ r) := ⟨pow_ne_zero _ (by omega)⟩
  let D := r + (k - 1) * m
  obtain ⟨Q, G, hG, _, hstep⟩ := exists_digit_representation k m r D hk hr (by dsimp [D]; omega)
    (sourceSeries R k hk m) (source_mahler k hk m)
  let State := Fin (D + 1) → R
  let view (v : State) : ℕ → R := fun n => coeff n ((vectorPolynomial v : PowerSeries R) * G)
  apply (Set.finite_range view).subset
  rintro g ⟨e, b, hb, rfl⟩
  have reach (e b : ℕ) (hb : b < k ^ e) (P : Polynomial R) (hP : P.natDegree ≤ D) :
      ∃ v : State, ∀ n, coeff (k ^ e * n + b) ((P : PowerSeries R) * G) = view v n := by
    induction e generalizing b P with
    | zero =>
      have hb0 : b = 0 := by simpa using hb
      refine ⟨coefficientVector D P, fun n => ?_⟩
      simp [hb0, view, vectors_inverse _ hP]
    | succ e ih =>
      let d := b % k
      have hd : d < k := Nat.mod_lt _ (by omega)
      have hq : b / k < k ^ e := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hb)
      obtain ⟨hdeg, hcoeff⟩ := hstep P hP d hd
      obtain ⟨v, hv⟩ := ih (b / k) hq _ hdeg
      refine ⟨v, fun n => ?_⟩
      rw [← hv]
      convert hcoeff (k ^ e * n + b / k) using 2
      rw [pow_succ', mul_add, mul_assoc, add_assoc, Nat.div_add_mod]
  let P : Polynomial R := (1 - Polynomial.X) ^ D
  obtain ⟨v, hv⟩ := reach e b hb P (basePolynomial_degree D)
  refine ⟨v, funext fun n => ?_⟩
  rw [← hv, show (P : PowerSeries R) = (1 - X) ^ D by simp [P], hG, source_coeff_cast]

private theorem valuation_of_remainder (b M n r : ℕ) (hb : 2 ≤ b)
    (hn : n ≠ 0) (hdiv : b ^ r ∣ M) (hval : padicValNat b n < r) :
    padicValNat b (n % M) = padicValNat b n := by
  have hb' : b ≠ 1 := by omega
  have equiv (j : ℕ) (hj : j ≤ r) : b ^ j ∣ n % M ↔ b ^ j ∣ n := by
    have hd := (pow_dvd_pow b hj).trans hdiv
    have he := (Nat.mod_add_div n M).symm
    constructor
    · intro h
      rw [he]
      exact dvd_add h (hd.trans (dvd_mul_right _ _))
    · intro h
      have hh : b ^ j ∣ n % M + M * (n / M) := he ▸ h
      exact (Nat.dvd_add_iff_left (hd.trans (dvd_mul_right _ _))).mpr hh
  have htop : ¬ b ^ r ∣ n := fun h => by
    have h' := (powerDividesIffValuation hb' hn).mp h
    omega
  have hm0 : n % M ≠ 0 := fun h => htop ((equiv r le_rfl).mp (h ▸ dvd_zero _))
  have hval' : padicValNat b (n % M) < r := by
    by_contra h
    exact htop ((equiv r le_rfl).mp ((powerDividesIffValuation hb' hm0).mpr (by omega)))
  apply le_antisymm
  · rw [← powerDividesIffValuation hb' hn]
    exact (equiv _ hval'.le).mp ((powerDividesIffValuation hb' hm0).mpr le_rfl)
  · rw [← powerDividesIffValuation hb' hm0]
    exact (equiv _ hval.le).mpr ((powerDividesIffValuation hb' hn).mpr le_rfl)

/-- A uniform bound on any divisor-base valuation gives a finite kernel for
the full valuation sequence. -/
theorem valuation_finite_kernel_of_bound (k b m B : ℕ) (hk : 2 ≤ k) (hb : 2 ≤ b)
    (hm : 0 < m) (hbk : b ∣ k) (hbound : ∀ n, padicValNat b (count k hk m n) ≤ B) :
    (digitKernel k (fun n => padicValNat b (count k hk m n))).Finite := by
  let r := B + 1
  have : NeZero (k ^ r) := ⟨pow_ne_zero _ (by omega)⟩
  have he : (fun n => padicValNat b (count k hk m n)) =
      (fun z : ZMod (k ^ r) => padicValNat b z.val) ∘
        (fun n => (count k hk m n : ZMod (k ^ r))) := by
    funext n
    simp only [Function.comp_apply, ZMod.val_natCast]
    exact (valuation_of_remainder b (k ^ r) _ r hb
      (count_positive k hk m n hm).ne' (pow_dvd_pow_of_dvd hbk r) (Nat.lt_succ_of_le (hbound n))).symm
  rw [he]
  exact finite_kernel_map (source_residue_finite_kernel k m r hk (by dsimp [r]; omega)) _

theorem bounded_of_digit_automatic {k : ℕ} {f : ℕ → ℕ} (h : DigitAutomatic k f) :
    ∃ B, ∀ n, f n ≤ B := by
  obtain ⟨State, hState, initial, step, out, h⟩ := h
  have : Finite State := hState
  exact ⟨(Set.finite_range out).toFinset.sup id, fun n => by
    rw [← h n]
    exact Finset.le_sup (f := fun j : ℕ => j) ((Set.finite_range out).mem_toFinset.mpr ⟨_, rfl⟩)⟩

/-- For the literal source sequence in any prime-power base, bounded valuation
is equivalent to automaticity in the prime base. -/
theorem prime_power_valuation_automatic_iff (p a m : ℕ) (hp : 2 ≤ p) (ha : 0 < a)
    (hk : 2 ≤ p ^ a) (hm : 0 < m) :
    DigitAutomatic p (fun n => padicValNat p (count (p ^ a) hk m n)) ↔
      ∃ B, ∀ n, padicValNat p (count (p ^ a) hk m n) ≤ B := by
  refine ⟨bounded_of_digit_automatic, ?_⟩
  rintro ⟨B, hB⟩
  apply automatic_of_finite_kernel hp
  apply finite_kernel_of_power hp ha
  exact valuation_finite_kernel_of_bound (p ^ a) p m B hk hp hm
    (dvd_pow_self p ha.ne') hB

end CompositePartitions
