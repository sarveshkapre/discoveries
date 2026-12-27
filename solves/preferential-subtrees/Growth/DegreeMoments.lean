import Growth.DegreeMean

/-!
# Positive moments in the finite attachment model

The same constant works for every real q>0 in the raw moment bound.
Below one split the normalized value at one. Above one use the size of
the host as a deterministic bound on the remaining power.
-/

noncomputable section
open Real
namespace PA.Degree
open PA.Tree

private theorem seed_difference (n : ℕ) (a : ℝ) (F G : Tree → Tree → ℝ) :
    seed n (fun u v => F u v - a * G u v) = seed n F - a * seed n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    let advance (H : Tree → Tree → ℝ) (u v : Tree) :=
      (S (slots u) (fun x => H x v) + S (slots v) (H u)) / (2*n+2)
    have eq : advance (fun u v => F u v - a * G u v) =
        fun u v => advance F u v - a * advance G u v := by
      funext u v
      simp only [advance, Sminus, Smul]
      ring
    exact (congrArg (seed n) eq).trans (ih (advance F) (advance G))

private theorem seed_linear_bound (n : ℕ) (F G : Tree → Tree → ℝ) {a b : ℝ}
    (le : ∀ u v, F u v ≤ b + a * G u v) :
    seed n F ≤ b + a * seed n G := by
  rw [← sub_le_iff_le_add, ← seed_difference]
  apply seed_bound
  intro i j _
  exact Ele fun u _ => Ele fun v _ => sub_le_iff_le_add.mpr (le u v)

/-- Loss in the exponent of the qth raw moment. -/
def loss (q : ℝ) := saving * min q 1

theorem loss_pos {q : ℝ} (hq : 0 < q) : 0 < loss q :=
  mul_pos saving_pos (lt_min hq zero_lt_one)

theorem power_le {q y n : ℝ} (hq : 0 < q) (hy : 0 ≤ y) (hy' : y ≤ n) (hn : 0 < n) :
    y ^ q ≤ n ^ (q - loss q) + (n ^ (q - loss q) / n ^ (1-saving)) * y := by
  rcases le_total q 1 with h | h
  · rw [loss, min_eq_left h]
    let a := n^(1-saving)
    have ha : 0 < a := by dsimp [a]; positivity
    have rel : n^(q-saving*q) = a^q := by
      rw [show q-saving*q = (1-saving)*q by ring, rpow_mul hn.le]
    rw [rel]
    rcases le_total y a with lo | lo
    · exact le_add_of_le_of_nonneg (rpow_le_rpow hy lo hq.le) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      have step := rpow_le_rpow_of_exponent_le ((one_le_div ha).mpr lo) h
      rw [rpow_one, div_rpow hy ha.le] at step
      calc
        y^q ≤ a^q * (y/a) := (div_le_iff₀' (by positivity)).mp step
        _ = _ := by change a^q*(y/a) = a^q/a*y; ring
  · rw [loss, min_eq_right h, mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← rpow_sub hn, show q-saving-(1-saving) = q-1 by ring]
    rcases hy.eq_or_lt with hy0 | hy0
    · rw [← hy0, Real.zero_rpow hq.ne', mul_zero]
    · have bound := rpow_le_rpow hy hy' (sub_nonneg.mpr h)
      rwa [rpow_sub_one hy0.ne', div_le_iff₀ hy0] at bound

def hostMoment (g : Tree) (q : ℝ) : ℝ :=
  seed (sz g - 2) fun u v => (optimum (fork u v) g : ℝ) ^ q

/-- An arbitrary host of the same order, with no law or randomness
assumed on its side. -/
theorem host_moment_gap (g : Tree) (hg : 2 ≤ sz g) {q : ℝ} (hq : 0 < q) :
    hostMoment g q ≤ (1 + constant) * w g ^ (q - loss q) := by
  let b := w g ^ (q - loss q)
  let z := w g ^ (1-saving)
  have hn := wp g
  have hb : 0 < b := rpow_pos_of_pos hn _
  have hz : 0 < z := rpow_pos_of_pos hn _
  have point (u v : Tree) : (optimum (fork u v) g : ℝ)^q ≤
      b + (b/z) * (optimum (fork u v) g : ℝ) :=
    power_le hq (Nat.cast_nonneg _) (optimum_le _ _) hn
  have higher : hostMoment g q ≤ b + b/z * hostMean g :=
    seed_linear_bound (sz g - 2) _ _ point
  have low : hostMean g ≤ constant * z := mean_gap g hg
  refine higher.trans ((add_le_add_right (mul_le_mul_of_nonneg_left low (by positivity)) b).trans ?_)
  change b + b/z*(constant*z) ≤ (1+constant)*b
  apply le_of_eq
  field_simp

/-- Average over the first independent seeded tree, and use it as the
host for the second. The denominator is always the common order n. -/
def independentMoment (n : ℕ) (q : ℝ) : ℝ :=
  seed (n - 2) fun u v => hostMoment (fork u v) q

/-- Real-order moment bound in the original two-draw experiment. -/
theorem independent_moment_gap {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 < q) :
    independentMoment n q ≤ (1 + constant) * (n:ℝ) ^ (q - loss q) := by
  apply seed_bound
  intro i j hij
  apply Ele
  intro a ha
  apply Ele
  intro b hb
  have size : sz (fork a b) = n := by rw [sz, ha, hb]; omega
  have le := host_moment_gap (fork a b) (by omega) hq
  simpa only [w, size] using le

end PA.Degree
