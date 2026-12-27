module

public import PALaw

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
/-- Preferential attachment started from a single edge, with n more vertices.
The endpoints are the roots of a and b. The denominator counts all half-edges. -/
def seed : ℕ → (Tree → Tree → ℝ) → ℝ
  | 0, F => F tip tip
  | n+1, F => seed n (fun a b =>
       (S (slots a) (fun u => F u b) + S (slots b) (F a)) / (2*n+2))

def pair (i j : ℕ) (F : Tree → Tree → ℝ) := E i (fun a => E j (F a))

lemma step_pair (i j n : ℕ) (F : Tree → Tree → ℝ) :
    pair i j (fun a b =>
       (S (slots a) (fun u => F u b) + S (slots b) (F a)) / (2*n+2)) =
    ((2*i+1)*pair (i+1) j F + (2*j+1)*pair i (j+1) F)/(2*n+2) := by
  have e (a : Tree) : E j (fun b => S (slots b) (F a)) = (2*j+1)* E (j+1) (F a) := by
    rw [Esucc, Ediv]; field_simp
  unfold pair
  simp only [Ediv,Eplus,ES,e,Emul]
  rw [Esucc i,Ediv]
  field_simp

/-- A bound uniform over deterministic splits is inherited by the edge model. -/
theorem seed_bound (n : ℕ) (F : Tree → Tree → ℝ) (M : ℝ)
    (h : ∀ i j : ℕ, i+j = n → pair i j F ≤ M) : seed n F ≤ M := by
  induction n generalizing F with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [seed]
    apply ih
    intro i j he
    rw [step_pair]
    apply (div_le_iff₀ (by positivity)).mpr
    have hi := mul_le_mul_of_nonneg_left (h (i+1) j (by omega))
      (show 0 ≤ 2*(i:ℝ)+1 by positivity)
    have hj := mul_le_mul_of_nonneg_left (h i (j+1) (by omega))
      (show 0 ≤ 2*(j:ℝ)+1 by positivity)
    subst n
    push_cast
    linarith
end PA
