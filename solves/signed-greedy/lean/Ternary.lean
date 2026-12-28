import Rule

/-!
Ternary coding for the integer recurrence in the five-coefficient family.
This file treats the arithmetic recurrence. Its connection to the ordinary
greedy sequence, including its initial two jumps, is a separate written proof.
-/
namespace SignedGreedy.Ternary

/-- After a digit 2 the physical sequence has an alternating tail.
We extend the recurrence formally after that digit for the coding theorem. -/
def value (q : ℤ) : ℕ → ℤ
  | 0 => 9*q*q + 20*q + 16
  | n+1 => (9*q+4)*(value q n / 3) + value q n % 3 + 3 - 6*q

def digit (q : ℤ) (n : ℕ) : ℤ := value q n % 3

/-- One new digit of q changes the current phase bijectively, preserving
all preceding phases. The factor multiplying z is 2 modulo 3. -/
theorem difference (n : ℕ) (q z : ℤ) :
    ∃ b : ℤ, value (q + 3^n*z) n - value q n = z*(2+3*b) := by
  induction n generalizing z with
  | zero =>
    refine ⟨6*q+3*z+6, ?_⟩
    simp only [value,pow_zero]
    ring
  | succ n ih =>
    let r := q+3^(n+1)*z
    obtain ⟨b,h⟩ := ih (3*z)
    rw [show q+3^n*(3*z)=r by dsimp [r]; ring] at h
    have delta : value r n - value q n = 3*(z*(2+3*b)) := by rw [h]; ring
    have same : value r n % 3 = value q n % 3 := by omega
    have quot : value r n / 3 = value q n / 3 + z*(2+3*b) := by omega
    refine ⟨6*q+2+(9*q+4)*b+3^n*(9*(value r n / 3)-6),?_⟩
    change value r (n+1) - value q (n+1) = _
    simp only [value,same,quot]
    generalize value q n / 3 = y
    dsimp only [r]
    ring

theorem lift_digit (q z : ℤ) (n : ℕ) :
    digit (q+3^n*z) n = (value q n + 2*z) % 3 := by
  obtain ⟨b,h⟩ := difference n q z
  rw [show z*(2+3*b) = 2*z+3*(z*b) by ring] at h
  unfold digit
  omega

/-- A word of length n selects exactly one residue class, with no
condition on the digits at positions n and beyond. -/
theorem word_class (p : ℕ → ℤ) (hp : ∀ i, 0 ≤ p i ∧ p i < 3) (n : ℕ) :
    ∃ a : ℤ, ∀ q : ℤ, (∀ i < n, digit q i = p i) ↔ ∃ z : ℤ, q = a+3^n*z := by
  induction n with
  | zero =>
    exact ⟨0, fun q => ⟨fun _ => ⟨q,by ring⟩,fun _ i hi => by omega⟩⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    let d := 2*(p n - value a n)
    have step (z : ℤ) : digit (a+3^n*z) n = p n ↔ ∃ w : ℤ, z=d+3*w := by
      rw [lift_digit]
      have := hp n
      constructor
      · intro he
        exact ⟨(z-d)/3, by dsimp [d]; omega⟩
      · rintro ⟨w,rfl⟩
        dsimp [d]
        omega
    refine ⟨a+3^n*d,fun q => ?_⟩
    constructor
    · intro h
      obtain ⟨z,rfl⟩ := (ha q).mp (fun i hi => h i (by omega))
      obtain ⟨w,rfl⟩ := (step z).mp (h n (by omega))
      exact ⟨w,by ring⟩
    · rintro ⟨w,rfl⟩
      rw [show a+3^n*d+3^(n+1)*w = a+3^n*(d+3*w) by ring]
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact (ha _).mpr ⟨_,rfl⟩ i h
      · exact (step _).mpr ⟨w,rfl⟩


end SignedGreedy.Ternary
