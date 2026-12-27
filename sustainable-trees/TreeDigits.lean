module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Extracting comparison data from the response at a root.
After deleting the root, C is the remaining adjacency matrix, b is the
incidence vector, and x is the normalized column or Perron vector.
A closed walk contributes even length. We never need an infinite series. -/
namespace TreeDigits
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {C : Matrix ι ι ℝ} {x b : ι → ℝ} {L : ℝ}

def moment (b : ι → ℝ) (C : Matrix ι ι ℝ) (x : ι → ℝ) (j : ℕ) : ℝ :=
  b ⬝ᵥ (C^j *ᵥ x)

lemma step (eq : L • x = b + C *ᵥ x) (j : ℕ) :
    L * moment b C x j = moment b C b j + moment b C x (j+1) := by
  unfold moment
  rw [← smul_eq_mul,← dotProduct_smul, ← mulVec_smul,eq,mulVec_add,dotProduct_add,
      pow_succ,mulVec_mulVec]

theorem two_step (eq : L • x = b + C *ᵥ x) (j : ℕ)
    (odd : moment b C b (2*j+1) = 0) :
    L^2 * moment b C x (2*j) = L * moment b C b (2*j) + moment b C x (2*(j+1)) := by
  have h := step eq (2*j+1)
  rw [odd] at h
  rw [show 2*(j+1)=2*j+1+1 by omega]
  linear_combination L * step eq (2*j) + h

/-- At a maximizer the loss of one unit of degree needs at least L
additional two-step walks. -/
theorem loss {d D : ℕ} {z t M : ℝ}
    (l : 0 < L) (rec : L^2*z = L*d + t) (lo : (D : ℝ) ≤ L*z) (bd : t ≤ M) :
    L * ((D:ℝ)-d) ≤ M := by
  nlinarith [mul_le_mul_of_nonneg_left lo l.le]

structure Digits (L : ℝ) (f : ℕ → ℕ) (z : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ z i
  step : ∀ i, L^2*z i = L*f i + z (i+1)

variable {f g : ℕ → ℕ} {z t : ℕ → ℝ}

def Earlier (f g : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ j < m, g j < f j ∧ ∀ i < j, f i = g i

theorem read_winner (a : Digits L f z) (b : Digits L g t) (l : 0 < L)
    {m : ℕ} (atTop : t 0 ≤ z 0) (small : ∀ i < m, z (i+1) < L) :
    Earlier f g m ∨ ((∀ i < m, f i = g i) ∧ t m ≤ z m) := by
  induction m with
  | zero => exact .inr ⟨by simp,atTop⟩
  | succ m ih =>
    rcases ih (fun i hi => small i (by omega)) with ⟨j,hj,win,eq⟩|⟨same,top⟩
    · exact .inl ⟨j,by omega,win,eq⟩
    have next := mul_le_mul_of_nonneg_left top (sq_nonneg L)
    rw [a.step m,b.step m] at next
    rcases lt_trichotomy (f m) (g m) with gt|eq|lt
    · have gap : (f m : ℝ) + 1 ≤ g m := by exact_mod_cast gt
      exfalso
      nlinarith [small m (by omega),b.pos (m+1),mul_le_mul_of_nonneg_left gap l.le]
    · rw [eq] at next
      exact .inr ⟨fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
        · exact same i h
        · exact eq, by linarith⟩
    · exact .inl ⟨m,by omega,lt,same⟩

/-- The two comparisons may be made at *different* spectral parameters. -/
theorem common {L' : ℝ} {z' t' : ℕ → ℝ} {m : ℕ}
    (a : Digits L f z) (b : Digits L g t) (l : 0 < L)
    (a' : Digits L' g t') (b' : Digits L' f z') (l' : 0 < L')
    (za : t 0 ≤ z 0) (tb : z' 0 ≤ t' 0)
    (small : ∀ i < m, z (i+1) < L) (small' : ∀ i < m, t' (i+1) < L') :
    ∀ i < m, f i = g i := by
  rcases read_winner a b l za small with first|⟨same,_⟩
  · rcases first with ⟨j,hj,jwin,eq⟩
    rcases read_winner a' b' l' tb small' with ⟨k,hk,kwin,eq'⟩|⟨same,_⟩
    · rcases lt_trichotomy j k with h|rfl|h
      · exact False.elim ((ne_of_lt jwin) (eq' j h))
      · omega
      · exact False.elim ((ne_of_lt kwin) (eq k h))
    · exact False.elim ((ne_of_lt jwin) (same j hj))
  · exact same

end TreeDigits
