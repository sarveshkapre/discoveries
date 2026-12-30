module

public import QuetBridge

@[expose] public section

/-!
The definitions below spell out the same quantities as the statement file.
The proof terms specialize the development in Quet to these definitions.
-/

namespace QuetPaper
open Real Filter Topology Finset
noncomputable section

/-- Start at one. At step n add the greatest positive-indexed sequence value at most n. -/
def FollowsRule (b : ℕ → ℕ) : Prop :=
  b 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ m, IsGreatest {v | ∃ i : ℕ, 1 ≤ i ∧ v = b i ∧ v ≤ n} m ∧ b (n+1) = b n + m

/-- Multiplier contributed by integrating a power and subtracting half its endpoint value. -/
def response (s : ℝ) : ℝ := 1 / (s + 1) - 1 / 2

/-- The exponent 1 + 2⁻⁽ᵏ⁺¹⁾ of the kth correction, indexed from zero. -/
def exponent (k : ℕ) : ℝ := 1 + (1 / 2 : ℝ) ^ (k + 1)

/-- Signed coefficient of this power in n²/2 − b(n). -/
def coeff : ℕ → ℝ
  | 0 => √2 / 3
  | k+1 => coeff k * response (exponent k) * (2 : ℝ) ^ exponent (k+1)

/-- The kth power correction at n, including its coefficient. -/
def term (k n : ℕ) : ℝ := coeff k * (n : ℝ) ^ exponent k

/-- The first r corrections, with the empty sum at r = 0. -/
def approx (r n : ℕ) : ℝ := ∑ k ∈ range r, term k n

/-- The infinite sum of the power corrections at n. -/
def seriesPart (n : ℕ) : ℝ := ∑' k : ℕ, term k n

/-- Error after removing the whole power series, divided by n. -/
def normalized (b : ℕ → ℕ) (n : ℕ) := ((n:ℝ)^2/2 - b n - seriesPart n) / n

/-- The two logarithmic terms in the size of each signed record, using natural logarithms. -/
def ridge (n : ℕ) := (log (log (n:ℝ)) - log (log (log (n:ℝ)))) / (8*log 2)

/-- Through every sufficiently large N the positive and negative records are each within a fixed constant of the ridge. -/
def BothExtremes (f : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ i : ℕ, 1 ≤ i → i ≤ N → |f i| ≤ ridge N + K) ∧
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ ridge N - K ≤ f i) ∧
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ ridge N - K ≤ -f i)

private lemma coeff_eq (k : ℕ) : coeff k = Quet.coeff k := by
  induction k with
  | zero => rw [coeff, Quet.coeff]
  | succ k ih => rw [coeff, Quet.coeff, ih]; rfl

private lemma term_eq : term = Quet.term := by
  funext k n
  rw [term, Quet.term, coeff_eq]
  rfl

private lemma series_eq : seriesPart = Quet.seriesPart := by
  funext n
  rw [seriesPart, Quet.seriesPart, term_eq]

private lemma approx_eq : approx = Quet.approx := by
  funext r n
  rw [approx, Quet.approx, term_eq]

private lemma normalized_eq : normalized = Quet.normalized := by
  funext b n
  rw [normalized, Quet.normalized, series_eq]

/-- Every fixed order, absolute convergence and the two record laws. -/
theorem powers_and_records {b : ℕ → ℕ} (hb : FollowsRule b) :
    (∀ r : ℕ, Tendsto (fun n : ℕ => ((n:ℝ)^2/2-b n-approx r n)/(n:ℝ)^exponent r)
      atTop (𝓝 (coeff r)) ∧ 0 < (-1:ℝ)^r * coeff r) ∧
    (∀ n : ℕ, Summable (fun k => |term k n|)) ∧
    BothExtremes (normalized b) := by
  simp only [approx_eq, coeff_eq, term_eq, normalized_eq]
  exact Quet.powers_and_records (b := b) hb

end

end QuetPaper

namespace QuetPaper.Means
open Real intervalIntegral MeasureTheory
noncomputable section

/-- Power-weighted integral from 1 to x divided by xᵃ, extended by zero at nonpositive x. -/
def avg (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then (∫ t in (1:ℝ)..x, a * t^(a-1) * f t) / x^a else 0

/-- Subtract the weighted integral from the function. -/
def cut (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - avg a f x

/-- Apply k successive subtractions with exponents a, 2a, 4a and so on. -/
def cascade : ℝ → ℕ → (ℝ → ℝ) → ℝ → ℝ
  | _, 0, f => f
  | a, k+1, f => cascade (2*a) k (cut a f)

end

end QuetPaper.Means

namespace QuetPaper
open Real Filter Topology Finset Means
noncomputable section

/-- The quadratic arc on a unit interval, evaluated at its fractional position. -/
def phase (x : ℝ) := x^2 - x

/-- Change of variable for the phase of the recurrence. -/
def clock (x : ℝ) := 2*x + 2*√x/3

/-- Starting point whose clock value is n. -/
def start (n : ℕ) := ((√(1+18*(n:ℝ))-1)/6)^2

/-- The ith iterated square root, starting at x. -/
def zoom (x : ℝ) : ℕ → ℝ
  | 0 => x
  | i+1 => √(zoom x i)

/-- Logarithmic threshold for stopping the square roots. -/
def threshold (i : ℕ) := (2:ℝ)^i * (2*i*log 2)

lemma threshold_exists (x : ℝ) : ∃ i : ℕ, log x ≤ threshold i := by
  have hp : 0 < 2 * log (2:ℝ) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨i,hi⟩ := exists_nat_gt (log x / (2 * log (2:ℝ)))
  refine ⟨i, ?_⟩
  have hi' := (div_lt_iff₀ hp).mp hi
  unfold threshold
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  linarith only [hi']

/-- The least index i with log x at most the threshold. -/
def depth (x : ℝ) : ℕ := Nat.find (threshold_exists x)

/-- A table agrees with the sequence at all positive indices through 4√n. -/
def PrefixOf (n : ℕ) (v b : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → (i:ℝ) ≤ 4*√n → v i = b i

/-- Consecutive entries in the allowed prefix bracket the phase argument. -/
def Brackets (n : ℕ) (v : ℕ → ℕ) (t : ℝ) (p : ℕ) : Prop :=
  1 ≤ p ∧ (p:ℝ)+1 ≤ 4*√n ∧ (v p:ℝ) ≤ clock t ∧ clock t < v (p+1)

/-- The centered quadratic arc read from this table, extended by zero when no bracket exists. -/
def fromTable (n : ℕ) (v : ℕ → ℕ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ p, Brackets n v t p then
      let p := h.choose
      phase ((clock t - v p)/((v (p+1):ℝ) - v p)) + 1/6
    else 0

/-- Alternating arc values at the retained scales, with the last two weighted corrections and the constant term. -/
def tableCorrection (n : ℕ) (v : ℕ → ℕ) : ℝ :=
  let x := start n
  let r := depth x - 1
  let R := fromTable n v
  let M := fun i => cascade 2 i (R - fun _ => 1/18) (zoom x i)
  (∑ i ∈ range r, (-1:ℝ)^i * R (zoom x i)) - 1/18 + (-1:ℝ)^r * (M r - M (r+1))

/-- Relative error scale (log log n / log n) to the power 1/8. -/
def speed (n : ℕ) := (log (log (n:ℝ))/log n)^(1/8:ℝ)

private lemma zoom_eq (x : ℝ) (k : ℕ) : zoom x k = Quet.zoom x k := by
  induction k with
  | zero => rw [zoom, Quet.zoom]
  | succ k ih => rw [zoom, Quet.zoom, ih]

private lemma cascade_eq (k : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    cascade a k f = Quet.Means.cascade a k f := by
  induction k generalizing a f with
  | zero => rw [cascade, Quet.Means.cascade]
  | succ k ih => rw [cascade, Quet.Means.cascade, ih]; rfl

private lemma table_eq : tableCorrection = Quet.tableCorrection := by
  funext n v
  unfold tableCorrection Quet.tableCorrection
  simp only [zoom_eq, cascade_eq]
  rfl

/-- The error bound is uniform over all completions of each prefix. -/
theorem prefix_expansion {b : ℕ → ℕ} (hb : FollowsRule b) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v, PrefixOf n v b →
      |(n:ℝ)^2/2 - b n - seriesPart n - n*tableCorrection n v| ≤
        K * ((n:ℝ) * speed n) := by
  rw [series_eq, table_eq]
  exact Quet.prefix_expansion (b := b) hb

end

end QuetPaper

namespace QuetPaper.Cut
open Real Filter Topology

/-- Largest input covered by a budget of j terms in the finite expansion. -/
def ceiling (j : ℕ) : ℕ := 2^(j^2 * 2^j)

lemma ceiling_exists (n : ℕ) : ∃ j, n ≤ ceiling j := by
  have h : n ≤ n^2 * 2^n :=
    (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact ⟨n,h.trans (Nat.lt_two_pow_self).le⟩

/-- The least J with n ≤ 2^(J² 2^J). -/
def budget (n : ℕ) := Nat.find (ceiling_exists n)

/-- Error divided by n when using h powers and the table at n. -/
noncomputable def prefixError (b : ℕ → ℕ) (v : ℕ → ℕ → ℕ) (n h : ℕ) : ℝ :=
  ((n:ℝ)^2/2 - b n - approx h n - n*tableCorrection n (v n)) / n

private lemma error_eq : prefixError = Quet.Cut.prefixError := by
  funext b v n h
  rw [prefixError, Quet.Cut.prefixError, table_eq, approx_eq]

/-- The change in the error as the number of powers drops from J to J−1 and J−2. -/
theorem prefix_trichotomy {b : ℕ → ℕ} (hb : FollowsRule b)
    {v : ℕ → ℕ → ℕ} (hv : ∀ n, PrefixOf n (v n) b) :
    Tendsto (fun n => prefixError b v n (budget n)) atTop (𝓝 0) ∧
    (∀ z : ℝ, ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun i => prefixError b v (2^(l i)) (budget (2^(l i)) - 1)) atTop (𝓝 z)) ∧
    Tendsto (fun n => |prefixError b v n (budget n - 2)|) atTop atTop := by
  rw [error_eq]
  exact Quet.Cut.prefix_trichotomy (b := b) hb (v := v) hv

end QuetPaper.Cut

#print axioms QuetPaper.powers_and_records
#print axioms QuetPaper.prefix_expansion
#print axioms QuetPaper.Cut.prefix_trichotomy
