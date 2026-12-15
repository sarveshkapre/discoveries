import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq

/- The lifting argument for the normalized triangle. The paper derives the
input recurrence and its coefficient congruences. This file only uses
integer differences, so no analytic or infinite sums are assumed in Lean. -/
namespace PeriodLift
abbrev Seq := ℕ → ℤ

def Rule (d : Seq) (c : ℤ) (i : ℕ) : Prop :=
  d (i+1) % 2 =
    (if i%4 = 2 then c + d (i-2) else
     if i%4 = 3 then c + d (i-2) + d (i-3) else 0) % 2

theorem block {d : Seq} {c : ℤ} (h : ∀ i, Rule d c i)
    (t : ℕ) (a : t%4=0) :
    d (t+1)%2=0 ∧ d (t+2)%2=0 ∧
    d (t+3)%2=(c+d t)%2 ∧ d (t+4)%2=(c+d t)%2 := by
  have h0 := h t
  have h1 := h (t+1)
  have h2 := h (t+2)
  have h3 := h (t+3)
  unfold Rule at h0 h1 h2 h3
  simp [a, show (t+1)%4=1 by omega, show (t+2)%4=2 by omega,
    show (t+3)%4=3 by omega,
    show t+3-2=t+1 by omega] at h0 h1 h2 h3
  refine ⟨h0, h1, h2, ?_⟩
  rw [show t+4=t+3+1 by omega, h3, add_right_comm]
  exact (Int.ModEq.refl (c+d t)).add (show d (t+1) ≡ 0 [ZMOD 2] from h0) |>.trans (by simp)

theorem advance {d : Seq} {c : ℤ} (h : ∀ i, Rule d c i)
    (i : ℕ) : d (i+8) % 2 = d i % 2 := by
  let j := 4*(i/4)
  have z : j%4=0 := by unfold j; omega
  have h0 := block h j z
  have h1 := block h (j+4) (by omega)
  have h2 := block h (j+8) (by omega)
  have h8 : d (j+8) ≡ d j [ZMOD 2] := by
    calc
      d (j+8) ≡ c+d (j+4) [ZMOD 2] := h1.2.2.2
      _ ≡ c+(c+d j) [ZMOD 2] := (Int.ModEq.refl c).add h0.2.2.2
      _ ≡ d j [ZMOD 2] := by
        rw [← add_assoc, ← two_mul, add_comm]
        simp [Int.ModEq, Int.add_emod]
  have ha : i=j ∨ i=j+1 ∨ i=j+2 ∨ i=j+3 := by unfold j; omega
  rcases ha with u|u|u|u
  · rw [u]; exact h8
  · rw [u, add_right_comm, h2.1, h0.1]
  · rw [u, add_right_comm, h2.2.1, h0.2.1]
  · rw [u, add_right_comm, h2.2.2.1, h0.2.2.1]
    exact (Int.ModEq.refl c).add h8

def gap (b : Seq) (k i : ℕ) : ℤ := b (i+2^k) - b i
def slope (b : Seq) (k i : ℕ) : ℤ := gap b k i / 2^k
def Lift (b : Seq) : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ m : ℕ, (∀ i ≤ m, (2:ℤ)^k ∣ gap b k i) →
  (2:ℤ)^k ∣ gap b k (m+1) ∧ Rule (slope b k) 1 m

theorem telescoping (b : Seq) (k i : ℕ) :
    gap b (k+1) i = gap b k (i+2^k)+gap b k i := by
  unfold gap
  rw [pow_succ, mul_two, ← add_assoc]
  omega

theorem multiple {d : Seq} {c : ℤ} (h : ∀ i, Rule d c i)
    (i s : ℕ) (hs : 8 ∣ s) : d (i+s)%2=d i%2 := by
  obtain ⟨r, rfl⟩ := hs
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ, ← add_assoc, advance h, ih]

def Period (b : Seq) (k s : ℕ) : Prop :=
  ∀ i, (2:ℤ)^k ∣ b (i+s) - b i

theorem at_level {b : Seq} (r : Lift b) {k : ℕ} (hk : 3 ≤ k)
    (h : (2:ℤ)^k ∣ gap b k 0) :
    Period b k (2^k) ∧ ∀ i, Rule (slope b k) 1 i := by
  have aux : ∀ m, ∀ i ≤ m, (2:ℤ)^k ∣ gap b k i := by
    intro m
    induction m with
    | zero =>
        intro i hi
        have : i = 0 := by omega
        exact this.symm ▸ h
    | succ m ih =>
        intro i hi
        by_cases he : i ≤ m
        · exact ih i he
        · have : i = m+1 := by omega
          rw [this]
          exact (r k hk m ih).1
  exact ⟨fun i => aux i i le_rfl, fun i => (r k hk i (aux i)).2⟩

theorem lift_period {b : Seq} {k : ℕ} (hk : 3 ≤ k)
    (p : Period b k (2^k)) (h : ∀ i, Rule (slope b k) 1 i) :
    Period b (k+1) (2^(k+1)) := by
  intro i
  have ha := multiple h i (2^k) (pow_dvd_pow 2 hk)
  have h2 : 2 ∣ slope b k (i+2^k)+slope b k i := by omega
  obtain ⟨t, ht⟩ := h2
  use t
  change gap b (k+1) i = _
  calc
    _ = gap b k (i+2^k) + gap b k i := telescoping b k i
    _ = (2:ℤ)^k * (slope b k (i+2^k)+slope b k i) := by
      rw [mul_add]
      exact congrArg₂ (·+·) (Int.mul_ediv_cancel' (p (i+2^k))).symm
        (Int.mul_ediv_cancel' (p i)).symm
    _ = _ := by rw [ht, pow_succ, mul_assoc]

theorem powers {b : Seq} (r : Lift b) (h : (8:ℤ) ∣ gap b 3 0)
    (k : ℕ) (hk : 3 ≤ k) :
    Period b k (2^k) ∧ ∀ i, Rule (slope b k) 1 i := by
  induction k, hk using Nat.le_induction with
  | base => exact at_level r le_rfl h
  | succ k hk ih =>
      exact at_level r (by omega) ((lift_period hk ih.1 ih.2) 0)

theorem not_half {b : Seq} {k : ℕ} (h : ∀ i, Rule (slope b k) 1 i) :
    ¬ Period b (k+1) (2^k) := by
  intro hp
  have even : ∀ i, 2 ∣ slope b k i := by
    intro i
    obtain ⟨t, ht⟩ := hp i
    refine ⟨t, ?_⟩
    unfold slope gap
    rw [ht, pow_succ, mul_assoc, Int.mul_ediv_cancel_left]
    exact pow_ne_zero _ (by decide)
  have h0 := (block h 0 rfl).2.2.2
  have e0 := even 0
  have e4 := even (0+4)
  omega
theorem Period.mult {b : Seq} {k s : ℕ} (p : Period b k s) (n : ℕ) :
    Period b k (s*n) := by
  induction n with
  | zero => intro i; simp
  | succ t ih =>
      intro i
      rw [Nat.mul_succ, ← add_assoc]
      simpa using Int.dvd_add (p (i+s*t)) (ih i)

theorem factor {b : Seq} {k s a : ℕ}
    (p : Period b k (2^(a+1))) (no : ¬ Period b k (2^a))
    (ps : Period b k s) (dv : 2^(a+1) ∣ s*2) : 2^(a+1) ∣ s := by
  obtain ⟨t, ht⟩ := dv
  have he : s = 2^a*t := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [ht, pow_succ]
    ring
  by_cases even : 2 ∣ t
  · obtain ⟨u, hu⟩ := even
    exact ⟨u, by rw [he, hu, pow_succ, mul_assoc]⟩
  · exfalso
    apply no
    have h : s = 2^a + 2^(a+1)*(t/2) := by
      calc
        s = 2^a*(1+2*(t/2)) := by rw [he]; congr 1; omega
        _ = _ := by rw [pow_succ]; ring
    intro i
    have h1 := ps i
    rw [h, ← add_assoc] at h1
    simpa using Int.dvd_sub h1 (p.mult (t/2) (i+2^a))

theorem exact_power {b : Seq} {k s a : ℕ}
    (p : Period b k (2^(a+1))) (no : ¬ Period b k (2^a))
    (ps : Period b k s) : 2^(a+1) ∣ s := by
  have aux : ∀ r, 2^(a+1) ∣ s*(2^r) → 2^(a+1) ∣ s := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ 2 r, ← mul_assoc]
      exact fun h => ih (factor p no (ps.mult (2^r)) h)
  exact aux (a+1) (dvd_mul_left _ _)

theorem Period.lower {b : Seq} {k l s : ℕ} (p : Period b k s) (hl : l ≤ k) :
    Period b l s := fun i => (pow_dvd_pow (2:ℤ) hl).trans (p i)

theorem half_from_double {b : Seq} {k s : ℕ} (p : Period b k (s*2))
    (hp : ∀ i < s, (2:ℤ)^k ∣ b (i+s) - b i) : Period b k s := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < s
    · exact hp i hi
    by_cases hs : s = 0
    · simp [hs]
    let j := i - s
    have ji : j+s=i := by unfold j; omega
    have h1 := p j
    rw [mul_two, ← add_assoc, ji] at h1
    have h2 := ih j (by unfold j; omega)
    rw [ji] at h2
    simpa using Int.dvd_sub h1 h2
def Seed (b : Seq) : Prop :=
  b 0 = 1 ∧ b 1 = 2 ∧ b 2 = 40 ∧ b 3 = 4135 ∧ b 4 = 1407545 ∧
  b 5 = 1206495850 ∧ b 6 = 2194529038300 ∧ b 7 = 7527127006270775 ∧
  b 8 = 44661502371608560825

theorem start {b : Seq} (s : Seed b) : (8:ℤ) ∣ gap b 3 0 := by
  obtain ⟨a, _, _, _, _, _, _, _, z⟩ := s
  change (8:ℤ) ∣ b 8 - b 0
  rw [z, a]; decide

theorem exact_period {b : Seq} (r : Lift b) (s : Seed b)
    (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    Period b k t ↔ 2 ^ max 2 k ∣ t := by
  have hp := powers r (start s)
  have p8 := (hp 3 le_rfl).1
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,_⟩ := s
  have p4 : Period b 2 (2^2) := by
    apply half_from_double (s:=4) (p8.lower (by decide))
    intro i hi
    change (4:ℤ) ∣ b (i+4) - b i
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hh with e|e|e|e <;> subst i
    · change (4:ℤ) ∣ b 4 - b 0; rw [a4, a0]; decide
    · change (4:ℤ) ∣ b 5 - b 1; rw [a5, a1]; decide
    · change (4:ℤ) ∣ b 6 - b 2; rw [a6, a2]; decide
    · change (4:ℤ) ∣ b 7 - b 3; rw [a7, a3]; decide
  have upper : Period b k (2 ^ max 2 k) := by
    by_cases small : k ≤ 2
    · rw [max_eq_left small]; exact p4.lower small
    rw [max_eq_right (by omega : 2 ≤ k)]
    exact (hp k (by omega)).1
  constructor
  · intro h
    rcases (show k ≤ 2 ∨ k = 3 ∨ 4 ≤ k by omega) with u|u|u
    · rw [max_eq_left u]
      have no : ¬ Period b 1 (2^1) := by
        intro h0
        have he : (2:ℤ) ∣ b 2-b 0 := h0 0
        rw [a2, a0] at he
        exact (by decide : ¬ (2:ℤ) ∣ 40-1) he
      exact exact_power (p4.lower (by decide)) no (h.lower hk)
    · subst k
      have no : ¬ Period b 3 (2^2) := by
        intro h0
        have he : (8:ℤ) ∣ b 6-b 2 := h0 2
        rw [a6, a2] at he
        exact (by decide : ¬ (8:ℤ) ∣ 2194529038300-40) he
      exact exact_power p8 no h
    · rw [max_eq_right (by omega : 2 ≤ k)] at upper ⊢
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact exact_power upper (not_half (hp j (by omega)).2) h
  · rintro ⟨l, rfl⟩
    exact upper.mult l
end PeriodLift
