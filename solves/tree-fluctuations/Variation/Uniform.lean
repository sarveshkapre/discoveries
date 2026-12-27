import Variation.Trees

/-!
# The law of a uniform recursive tree

The list `trees n` contains one outcome for each parent history, so
equal shapes keep their multiplicity. Its length is (n−1)! when n>0.
`pair n m` is expectation in two independent trees.
-/

noncomputable section
namespace Variation
open Variation.Tree

def trees : ℕ → List Tree
  | 0 => []
  | 1 => [tip]
  | n+2 => (trees (n+1)).flatMap grow

theorem trees_step (n : ℕ) (hn : 0 < n) : trees (n+1) = (trees n).flatMap grow := by
  cases n
  · omega
  · rw [trees]

theorem trees_order (n : ℕ) (t : Tree) (h : t ∈ trees n) : t.order = n := by
  induction n generalizing t with
  | zero => simp [trees] at h
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simp [trees] at h
      rw [h, order_tip]
    rw [trees_step n (by omega)] at h
    obtain ⟨u,hu,g⟩ := List.mem_flatMap.mp h
    rw [grow_order g, ih u hu]

theorem trees_length_step (n : ℕ) (hn : 0 < n) :
    (trees (n+1)).length = (trees n).length * n := by
  suffices ((trees (n+1)).length:ℝ) = ((trees n).length:ℝ) * n by exact_mod_cast this
  calc
    _ = total (trees (n+1)) (fun _ => 1) := by simp
    _ = total (trees n) (fun _ => n) := by
      rw [trees_step n hn, total.bind]
      exact total.cong fun x hx => by simp [trees_order n x hx]
    _ = _ := by simp

theorem trees_length (n : ℕ) : (trees (n+1)).length = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trees_length_step (n+1) (by omega), ih, Nat.factorial_succ, mul_comm]

theorem length_pos {n : ℕ} (hn : 0 < n) : 0 < ((trees n).length:ℝ) := by
  obtain _|n := n
  · omega
  rw [trees_length]
  exact_mod_cast Nat.factorial_pos n

def mean (n : ℕ) (f : Tree → ℝ) := total (trees n) f / (trees n).length

namespace mean
variable {n : ℕ} {f g : Tree → ℝ}

@[simp] theorem one (f : Tree → ℝ) : mean 1 f = f tip := by simp [mean,trees]

theorem const (hn : 0 < n) (c : ℝ) : mean n (fun _ => c) = c := by
  have := length_pos hn
  rw [mean,total.const, mul_comm]
  exact mul_div_cancel_right₀ c this.ne'

@[simp] theorem zero (n : ℕ) : mean n (fun _ => 0) = 0 := by simp [mean]

theorem mono (h : ∀ t : Tree, t.order = n → f t ≤ g t) : mean n f ≤ mean n g :=
  div_le_div_of_nonneg_right (total.mono fun t ht => h t (trees_order n _ ht)) (by positivity)

theorem cong (h : ∀ t : Tree, t.order = n → f t = g t) : mean n f = mean n g :=
  le_antisymm (mono fun t ht => (h t ht).le) (mono fun t ht => (h t ht).ge)

theorem nonneg (h : ∀ t : Tree, t.order = n → 0 ≤ f t) : 0 ≤ mean n f := by
  simpa only [zero] using mono (f := fun _ => 0) h

theorem add (n : ℕ) (f g : Tree → ℝ) :
    mean n (fun t => f t + g t) = mean n f + mean n g := by
  rw [mean,total.add,add_div]; rfl

theorem sub (n : ℕ) (f g : Tree → ℝ) :
    mean n (fun t => f t - g t) = mean n f - mean n g := by
  rw [mean,total.sub,sub_div]; rfl

theorem mul (n : ℕ) (c : ℝ) (f : Tree → ℝ) :
    mean n (fun t => c * f t) = c * mean n f := by
  rw [mean,total.mul,mul_div_assoc]; rfl

theorem mul_right (n : ℕ) (f : Tree → ℝ) (c : ℝ) :
    mean n (fun t => f t * c) = mean n f * c := by
  simp only [mul_comm _ c,mul]

theorem div (n : ℕ) (f : Tree → ℝ) (c : ℝ) :
    mean n (fun t => f t / c) = mean n f / c := by
  simp only [div_eq_mul_inv,mul_right]

theorem commute {α : Type*} (n : ℕ) (l : List α) (h : Tree → α → ℝ) :
    mean n (fun t => total l (h t)) = total l (fun a => mean n (fun t => h t a)) := by
  simp only [mean, total.div]
  rw [total.comm]

theorem sum {α : Type*} (n : ℕ) (s : Finset α) (h : Tree → α → ℝ) :
    mean n (fun t => ∑ i ∈ s, h t i) = ∑ i ∈ s, mean n (fun t => h t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, add, ih]

theorem swap (n m : ℕ) (h : Tree → Tree → ℝ) :
    mean n (fun t => mean m (h t)) = mean m (fun u => mean n (fun t => h t u)) := by
  simp only [mean, total.div]
  rw [total.comm, div_right_comm]

theorem step (hn : 0 < n) (f : Tree → ℝ) :
    mean (n+1) f = mean n (fun t => total t.grow f / n) := by
  rw [mean, trees_length_step n hn, trees_step n hn, total.bind, Nat.cast_mul, mean,
    total.div, div_div, mul_comm (n:ℝ)]

end mean

def pair (n m : ℕ) (f : Tree → Tree → ℝ) := mean n (fun t => mean m (f t))

namespace pair
variable {n m : ℕ} {f g : Tree → Tree → ℝ}

theorem mono (h : ∀ t u : Tree, t.order = n → u.order = m → f t u ≤ g t u) :
    pair n m f ≤ pair n m g :=
  mean.mono fun t ht => mean.mono fun u hu => h t u ht hu

theorem cong (h : ∀ t u : Tree, t.order = n → u.order = m → f t u = g t u) :
    pair n m f = pair n m g :=
  mean.cong fun t ht => mean.cong fun u hu => h t u ht hu

theorem nonneg (h : ∀ t u : Tree, t.order = n → u.order = m → 0 ≤ f t u) :
    0 ≤ pair n m f :=
  mean.nonneg fun t ht => mean.nonneg fun u hu => h t u ht hu

theorem const (hn : 0 < n) (hm : 0 < m) (c : ℝ) : pair n m (fun _ _ => c) = c := by
  simp only [pair,mean.const hn,mean.const hm]

theorem swap (n m : ℕ) (h : Tree → Tree → ℝ) :
    pair n m h = pair m n (fun u t => h t u) := mean.swap n m h

theorem add (n m : ℕ) (f g : Tree → Tree → ℝ) :
    pair n m (fun t u => f t u + g t u) = pair n m f + pair n m g := by
  simp only [pair,mean.add]

theorem sub (n m : ℕ) (f g : Tree → Tree → ℝ) :
    pair n m (fun t u => f t u - g t u) = pair n m f - pair n m g := by
  simp only [pair,mean.sub]

theorem mul (n m : ℕ) (c : ℝ) (f : Tree → Tree → ℝ) :
    pair n m (fun t u => c * f t u) = c * pair n m f := by
  simp only [pair,mean.mul]

theorem div (n m : ℕ) (f : Tree → Tree → ℝ) (c : ℝ) :
    pair n m (fun t u => f t u / c) = pair n m f / c := by
  simp only [pair,mean.div]

end pair
end Variation
