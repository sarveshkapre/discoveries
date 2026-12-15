import PeriodLift
import Mathlib.Algebra.BigOperators.ModEq

/- Use only finite sums. Integer representatives may depend on precision. -/
namespace PeriodLift
open Finset
abbrev MatrixRows := ℕ → ℕ → ℤ

def row (c : MatrixRows) (m L : ℕ) (f : Seq) : ℤ :=
  ∑ j ∈ range L, c m j * f (m-j)

def mask (m j : ℕ) : ℤ :=
  (if j=2 then (if m%4=2 ∨ m%4=3 then 1 else 0) else 0) +
  (if j=3 then (if m%4=3 then 1 else 0) else 0)

def pattern (m : ℕ) (d : Seq) : ℤ :=
  if m%4=2 then d (m-2) else
  if m%4=3 then d (m-2) + d (m-3) else 0

theorem reduce_row {c : MatrixRows} {m L : ℕ} (hl : 3 < L)
    (h : ∀ j, c m j ≡ mask m j [ZMOD 2]) (d : Seq) :
    row c m L d ≡ pattern m d [ZMOD 2] := by
  calc
    _ ≡ row mask m L d [ZMOD 2] := Int.ModEq.sum fun j _ => (h j).mul_right _
    _ = pattern m d := by
      unfold row mask
      simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_range,
        if_pos hl, if_pos (show 2 < L by omega)]
      unfold pattern
      by_cases u : m%4=2
      · simp [u]
      by_cases v : m%4=3
      · simp [v]
      simp [u, v]

theorem term_shift {b d : Seq} {m s : ℕ} {q a : ℤ} {c e : MatrixRows}
    (hz : ∀ j > m, c m j = 0 ∧ e m j = 0)
    (hq : a ∣ q) (hs : ∀ j, c (m+s) j ≡ c m j + q * e m j [ZMOD q*a])
    (hb : ∀ i ≤ m, b (i+s) - b i = q * d i) (j : ℕ) :
    c (m+s) j * b (m+s-j) - c m j * b (m-j) ≡
      q * (c m j * d (m-j) + e m j * b (m-j)) [ZMOD q*a] := by
  have hc := ((hs j).mul_right (b (m+s-j))).sub_right (c m j * b (m-j))
  refine hc.trans ?_
  by_cases hj : j ≤ m
  · rw [show m+s-j=m-j+s by omega]
    have he := hb (m-j) (by omega)
    rw [show b (m-j+s)=q*d (m-j)+b (m-j) by omega]
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨x, hx⟩ := hq
    exact ⟨-x * e m j * d (m-j), by rw [hx]; ring⟩
  · obtain ⟨u,v⟩ := hz j (by omega)
    simp [u,v]

theorem row_shift {b d : Seq} {m s : ℕ} {q a : ℤ} {c e : MatrixRows}
    (hz : ∀ j > m, c m j = 0 ∧ e m j = 0)
    (hq : a ∣ q) (hs : ∀ j, c (m+s) j ≡ c m j + q * e m j [ZMOD q*a])
    (hb : ∀ i ≤ m, b (i+s) - b i = q * d i) (L : ℕ) :
    row c (m+s) L b - row c m L b ≡
      q * (row c m L d + row e m L b) [ZMOD q*a] := by
  unfold row
  rw [← sum_sub_distrib, ← sum_add_distrib, Finset.mul_sum]
  exact Int.ModEq.sum fun j _ => term_shift hz hq hs hb j

theorem divide_gap {q a x u : ℤ} (hq : q ≠ 0)
    (h : x ≡ q*u [ZMOD q*a]) :
    q ∣ x ∧ x/q ≡ u [ZMOD a] := by
  have hd := (h.of_dvd (dvd_mul_right q a)).dvd_iff.mpr (dvd_mul_right q u)
  refine ⟨hd, Int.ModEq.mul_left_cancel' hq ?_⟩
  rwa [Int.mul_ediv_cancel' hd]

structure DataAt (b : Seq) (k : ℕ) (c e : MatrixRows) : Prop where
  zero : ∀ m j, m < j → c m j = 0 ∧ e m j = 0
  parity : ∀ m j, c m j ≡ mask m j [ZMOD 2]
  tangent : ∀ m j, e m j ≡ c m j [ZMOD 2]
  recurrence : ∀ m L, m < L → b (m+1) ≡ row c m L b [ZMOD (2:ℤ)^k*2^(k-2)]
  taylor : ∀ m j, c (m+2^k) j ≡ c m j + (2:ℤ)^k * e m j [ZMOD (2:ℤ)^k*2^(k-2)]
  translate : ∀ l, 2 ≤ l → l ≤ k-2 → ∀ m j,
    c (m+2^(l+1)) j ≡ c m j [ZMOD (2:ℤ)^l] ∧
    e (m+2^(l+1)) j ≡ e m j [ZMOD (2:ℤ)^l]

def Input (b : Seq) : Prop := ∀ k, 3 ≤ k → ∃ c e, DataAt b k c e

variable {b : Seq} {k : ℕ} {c e : MatrixRows}

theorem difference (u : DataAt b k c e) {m L : ℕ} (hl : m+2^k < L)
    (h : ∀ i ≤ m, (2:ℤ)^k ∣ gap b k i) :
    (2:ℤ)^k ∣ gap b k (m+1) ∧
    slope b k (m+1) ≡ row c m L (slope b k) + row e m L b [ZMOD (2:ℤ)^(k-2)] := by
  apply divide_gap (pow_ne_zero _ (by decide))
  have hd := (u.recurrence _ _ hl).sub (u.recurrence m L (lt_of_le_of_lt (Nat.le_add_right _ _) hl))
  unfold gap
  rw [show m+1+2^k=m+2^k+1 by omega]
  exact hd.trans (row_shift (u.zero m) (pow_dvd_pow 2 (Nat.sub_le _ _)) (u.taylor m)
    (fun i hi => (Int.mul_ediv_cancel' (h i hi)).symm) L)

theorem parity_recurrence (u : DataAt b k c e) (hk : 3 ≤ k) :
    ∀ m, Rule b 0 m := by
  intro m
  have h2 : (2:ℤ) ∣ 2^k * 2^(k-2) :=
    (pow_dvd_pow 2 (by omega : 1 ≤ k)).trans (dvd_mul_right _ _)
  have h := ((u.recurrence m (m+4) (by omega)).of_dvd h2).trans
    (reduce_row (by omega) (u.parity m) b)
  simpa only [Rule, zero_add, pattern, Int.ModEq] using h

theorem parity_bits (h : ∀ m, Rule b 0 m) (hb : b 0 = 1) (m : ℕ) :
    b m % 2 = if m%4=0 ∨ m%4=3 then 1 else 0 := by
  let t := 4*(m/4)
  have g : t%4=0 := by unfold t; omega
  have j : b t % 2 = 1 := by
    unfold t
    generalize m/4 = a
    induction a with
    | zero => simp [hb]
    | succ a ih =>
      have h0 := (block h (4*a) (by omega)).2.2.2
      rw [Nat.mul_succ, h0, zero_add]
      exact ih
  obtain ⟨u,v,w,_⟩ := block h t g
  rw [zero_add, j] at w
  have hs : m=t ∨ m=t+1 ∨ m=t+2 ∨ m=t+3 := by unfold t; omega
  rcases hs with a|a|a|a <;> rw [a] <;> split <;> omega

theorem lift_input (w : Input b) (h0 : b 0 = 1) : Lift b := by
  intro k hk m h
  obtain ⟨c,e,u⟩ := w k hk
  let L := m+2^k+4
  have hl : 3 < L := show 4 ≤ m+2^k+4 from Nat.le_add_left _ _
  have hh := difference u (m:=m) (L:=L) (by unfold L; omega) h
  refine ⟨hh.1, ?_⟩
  have htwo : (2:ℤ) ∣ 2^(k-2) := pow_dvd_pow 2 (by omega : 1 ≤ k-2)
  have p := (hh.2.of_dvd htwo).trans
    ((reduce_row hl (u.parity m) (slope b k)).add
    (reduce_row hl (fun j => (u.tangent m j).trans (u.parity m j)) b))
  have g := parity_recurrence u hk
  have t : pattern m b ≡ (if m%4=2 ∨ m%4=3 then 1 else 0) [ZMOD 2] := by
    have g1 : b (m+1) % 2 = pattern m b % 2 := by
      simpa only [Rule, zero_add, pattern] using g m
    unfold Int.ModEq
    rw [← g1, parity_bits g h0]
    split <;> split <;> omega
  have r := p.trans ((Int.ModEq.refl _).add t)
  unfold Rule
  unfold pattern Int.ModEq at r
  by_cases v : m%4=2
  · simpa [v, add_comm] using r
  by_cases v' : m%4=3
  · simpa [v', add_comm, add_left_comm, add_assoc] using r
  simpa [v,v'] using r

theorem from_coefficients (w : Input b) (s : Seed b) (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    Period b k t ↔ 2 ^ max 2 k ∣ t :=
  exact_period (lift_input w s.1) s k hk t
theorem translate_row {u : MatrixRows} {m L s : ℕ} {a : ℤ}
    (hz : ∀ j > m, u m j = 0)
    (hc : ∀ j, u (m+s) j ≡ u m j [ZMOD a])
    (hp : ∀ i, a ∣ b (i+s) - b i) :
    row u (m+s) L b ≡ row u m L b [ZMOD a] := by
  refine Int.ModEq.sum (fun j _ => ((hc j).mul_right _).trans ?_)
  by_cases hj : j ≤ m
  · rw [show m+s-j=m-j+s by omega]
    exact (Int.modEq_iff_dvd.mpr (hp (m-j))).symm.mul_left _
  simp [hz j (by omega)]

theorem same_row {u : MatrixRows} {d : Seq} {m L s : ℕ} {a : ℤ}
    (hz : ∀ j > m, u m j = 0)
    (hc : ∀ j, u (m+s) j ≡ u m j [ZMOD a*2])
    (hp : ∀ i, b (i+s) - b i = a * d i) :
    row u (m+s) L b - row u m L b ≡ a * row u m L d [ZMOD a*2] := by
  unfold row
  rw [← sum_sub_distrib, Finset.mul_sum]
  apply Int.ModEq.sum
  intro j _
  refine (((hc j).mul_right _).sub_right _).trans ?_
  by_cases hj : j ≤ m
  · rw [show m+s-j=m-j+s by omega, ← mul_sub, hp, mul_left_comm]
  simp [hz j (by omega)]

theorem slope_row (u : DataAt b k c e) (p : Period b k (2^k))
    {m L l : ℕ} (hl : l ≤ k-2) (hL : m+2^k < L) :
    slope b k (m+1) ≡ row c m L (slope b k) + row e m L b [ZMOD (2:ℤ)^l] :=
  (difference u hL (fun i _ => p i)).2.of_dvd (pow_dvd_pow 2 hl)

theorem homogeneous (u : DataAt b k c e) (p : Period b k (2^k)) (l : ℕ)
    (hl : 1 ≤ l) (hu : l+1 ≤ k-2)
    (pb : Period b (l+1) (2^(l+2)))
    (d : Seq) (defn : ∀ i, slope b k (i+2^(l+2)) - slope b k i = (2:ℤ)^l*d i) :
    ∀ i, Rule d 0 i := by
  intro m
  let s := 2^(l+2)
  let L := m+s+2^k+4
  have hL : m+s+2^k < L := Nat.lt_add_of_pos_right (by decide : 0 < 4)
  have hL' : m+2^k < L := lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right m s) _) hL
  have h3 : 3 < L := Nat.le_add_left _ _
  have g := u.translate (l+1) (by omega) hu m
  have t : row e (m+s) L b ≡ row e m L b [ZMOD (2:ℤ)^(l+1)] :=
    translate_row (fun j hj => (u.zero m j hj).2) (fun j => (g j).2) pb
  have a := slope_row u p hu hL
  have z := slope_row u p hu hL'
  have r := (a.sub z).trans (((Int.ModEq.refl _).add t).sub_right _)
  rw [add_sub_add_right_eq_sub, show m+s+1=m+1+2^(l+2) by unfold s; omega, defn,
      pow_succ (2:ℤ) l] at r
  have r' : row c (m+s) L (slope b k) - row c m L (slope b k) ≡
      (2:ℤ)^l*row c m L d [ZMOD (2:ℤ)^l*2] := by
    apply same_row (fun j hj => (u.zero m j hj).1) _ defn
    rw [← pow_succ]
    exact fun j => (g j).1
  have m2 := Int.ModEq.mul_left_cancel' (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0)) (r.trans r')
  have v := m2.trans (reduce_row h3 (u.parity m) d)
  simpa only [Rule, zero_add, pattern, Int.ModEq] using v

theorem period_four {d : Seq} (h : ∀ i, Rule d 0 i) (i : ℕ) : d (i+4) % 2 = d i % 2 := by
  let t := 4*(i/4)
  have ht : t%4=0 := by unfold t; omega
  have h0 := block h t ht
  have h1 := block h (t+4) (by omega)
  have hs : i=t ∨ i=t+1 ∨ i=t+2 ∨ i=t+3 := by unfold t; omega
  simp only [zero_add] at h0 h1
  rcases hs with u|u|u|u
  · rw [u, h0.2.2.2]
  · rw [u, add_right_comm, h1.1, h0.1]
  · rw [u, add_right_comm, h1.2.1, h0.2.1]
  · rw [u, add_right_comm, h1.2.2.1, h0.2.2.1, h0.2.2.2]
theorem slope_period (w : Input b) (s : Seed b) (hk : 3 ≤ k)
    (l : ℕ) (h : 1 ≤ l) (a : l ≤ k-2) :
    Period (slope b k) l (2^(l+2)) := by
  obtain ⟨c,e,u⟩ := w k hk
  obtain ⟨p,r⟩ := powers (lift_input w s.1) (start s) k hk
  induction l,h using Nat.le_induction with
  | base =>
    intro i
    exact Int.modEq_iff_dvd.mp (show slope b k i ≡ slope b k (i+8) [ZMOD 2] from
      (advance r i).symm)
  | succ l hl ih =>
    let d : Seq := fun i => (slope b k (i+2^(l+2)) - slope b k i) / (2:ℤ)^l
    have hd : ∀ i, slope b k (i+2^(l+2)) - slope b k i = (2:ℤ)^l*d i :=
      fun i => (Int.mul_ediv_cancel' (ih (by omega) i)).symm
    have pb : Period b (l+1) (2^(l+2)) :=
      (from_coefficients w s _ (by omega) _).mpr (pow_dvd_pow 2 (by omega))
    have T := homogeneous u p l hl a pb d hd
    intro i
    obtain ⟨t,ht⟩ : 4 ∣ 2^(l+2) := pow_dvd_pow 2 (by omega : 2 ≤ l+2)
    have hper : d (i+2^(l+2))%2 = d i%2 := by
      rw [ht]
      clear ht
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, ← add_assoc, period_four T]
        exact ih
    obtain ⟨v,hv⟩ : 2 ∣ d (i+2^(l+2)) + d i := by omega
    refine ⟨v,?_⟩
    rw [show l.succ+2=l+2+1 by omega, pow_succ (2:ℕ) (l+2), mul_two, ← add_assoc]
    calc
      _ = (slope b k (i+2^(l+2)+2^(l+2)) - slope b k (i+2^(l+2))) +
            (slope b k (i+2^(l+2))-slope b k i) := by ring
      _ = _ := by rw [hd,hd, ← mul_add,hv,pow_succ (2:ℤ) l,mul_assoc]

theorem slope_telescope (w : Input b) (s : Seed b) (hk : 3 ≤ k) (i : ℕ) :
    (2:ℤ) * slope b (k+1) i = slope b k (i+2^k) + slope b k i := by
  have hp := powers (lift_input w s.1) (start s)
  apply mul_left_cancel₀ (pow_ne_zero k (by decide : (2:ℤ) ≠ 0))
  rw [← mul_assoc, ← pow_succ, mul_add]
  unfold slope
  rw [Int.mul_ediv_cancel' (show (2:ℤ)^(k+1) ∣ gap b (k+1) i from (hp (k+1) (by omega)).1 i),
    Int.mul_ediv_cancel' (show (2:ℤ)^k ∣ gap b k (i+2^k) from (hp k hk).1 _),
    Int.mul_ediv_cancel' (show (2:ℤ)^k ∣ gap b k i from (hp k hk).1 i)]
  exact telescoping b k i

theorem slope_stability (w : Input b) (s : Seed b) (hk : 3 ≤ k) (i : ℕ) :
    (2:ℤ)^(k-3) ∣ slope b (k+1) i - slope b k i := by
  have hp := slope_period w s hk (k-2) (by omega) le_rfl i
  rw [show k-2+2=k by omega] at hp
  apply Int.dvd_of_mul_dvd_mul_left (by decide : (2:ℤ) ≠ 0)
  rw [← pow_succ', show k-3+1=k-2 by omega, mul_sub, slope_telescope w s hk]
  convert hp using 1
  ring

#print axioms PeriodLift.from_coefficients
#print axioms PeriodLift.slope_period
#print axioms PeriodLift.slope_stability
end PeriodLift
