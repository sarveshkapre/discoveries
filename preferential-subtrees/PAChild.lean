module

public import PALaw

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
/-- Central binomial coefficient divided by 4^n, defined by its ratio. -/
def b : ℕ → ℝ
  | 0 => 1
  | i+1 => (2*i+1)*b i/(2*((i:ℝ)+1))

@[simp] lemma b_zero : b 0 = 1 := rfl
lemma b_next (i : ℕ) : b (i+1) = (2*i+1)*b i/(2*((i:ℝ)+1)) := rfl
lemma bp (i : ℕ) : 0 < b i := by
  induction i with
  | zero => rw [b_zero]; norm_num
  | succ i ih => rw [b_next]; positivity

def d (i : ℕ) := b i - b (i+1)

lemma d_eq (i : ℕ) : d i = b i / (2*((i:ℝ)+1)) := by
  rw [d,b_next]
  field_simp
  ring

lemma dp (i : ℕ) : 0 < d i := by rw [d_eq]; have := bp i; positivity

lemma d_mul (i : ℕ) : d i * (2*i+1) = b (i+1) := by rw [d_eq,b_next]; ring

lemma d_sum (n : ℕ) : ∑ i ∈ range n, d i = 1-b n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih,d]; ring

lemma telescope (n : ℕ) (f : Tree → ℝ) :
    (∑ i ∈ range n, d i * E i (drift f)) =
      - f tip + (∑ i ∈ range n, d i * E i f) + b n * E n f := by
  induction n with
  | zero => simp [Ezero]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, Edrift, ← mul_assoc, d_mul, d]
    ring

lemma EK_step (n : ℕ) (f : Tree → ℝ) :
    (2*n+1) * E (n+1) (K f) = (2*n+1) * E n (K f) +
      (E n (K (fun _ => 1))+1) * f tip + E n (K (drift f)) := by
  have e : E n (fun t => S (slots t) (K f)) =
      E n (fun t => (2*n+1) * K f t + (K (fun _ => 1) t+1) * f tip + K (drift f) t) := by
    apply Econgr
    intro t ht
    change J (K f) t = _
    rw [slots_children, w_of ht]
    ring
  rw [Esucc, Ediv, e, Eplus, Eplus, Emul, Emul', Eplus, Econst]
  field_simp

/-- Exact mean measure. No independence of different children is assumed. -/
theorem child_law (n : ℕ) (f : Tree → ℝ) :
    b n * E n (K f) = ∑ i ∈ range n, d i * E i f := by
  induction n generalizing f with
  | zero => simp [Ezero,K]
  | succ n ih =>
    have h₁ : b n * E n (K (fun _ => 1)) = 1 - b n := by
      rw [ih]
      simp only [Econst, mul_one, d_sum]
    have h₂ := ih (drift f)
    rw [telescope, ← ih] at h₂
    have h₃ := congrArg (fun x : ℝ => b n * x) (EK_step n f)
    rw [sum_range_succ, ← ih, d_eq, b_next]
    field_simp
    linear_combination h₃ + f tip * h₁ + h₂

lemma child_scaled (n : ℕ) (f : Tree → ℝ) :
    E n (K f) = (∑ i ∈ range n, d i * E i f) / b n := by
  rw [← child_law]
  exact (mul_div_cancel_left₀ _ (bp n).ne').symm

lemma child_le {n : ℕ} {f : Tree → ℝ} {u : ℕ → ℝ} (h : ∀ i < n, E i f ≤ u i) :
    b n * E n (K f) ≤ ∑ i ∈ range n, d i * u i := by
  rw [child_law]
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (dp i).le)
end PA
