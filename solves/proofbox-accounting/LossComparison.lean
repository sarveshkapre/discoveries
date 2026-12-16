import Std

/-! Comparison of two exposure functions on a common set of feasible
capacity increases. A signed difference matters when the baseline is fixed.
X is the set of admissible choices. S indexes gate sets.
The paper supplies the matching and cut identifications. -/
namespace LossComparison

structure Envelope {X S : Type} (p q : X → Int) (base value : S → Int)
    (off : X → S → Int) : Prop where
  cut : ∀ x s, q x ≤ base s + off x s
  tight : ∀ x, ∃ s, q x = base s + off x s
  erase : ∀ x s, p x ≤ value s + off x s
  realize : ∀ s, ∃ x, off x s = 0 ∧ value s ≤ p x

variable {X S : Type} {p q : X → Int} {b v : S → Int} {off : X → S → Int}

theorem uniform_iff (e : Envelope p q b v off) (δ : Int) :
    (∀ x, p x - q x ≤ δ) ↔ (∀ s, v s - b s ≤ δ) := by
  constructor
  · intro h s
    obtain ⟨x,hx,hu⟩ := e.realize s
    have := e.cut x s
    have := h x
    omega
  · intro h x
    obtain ⟨s,hs⟩ := e.tight x
    have := e.erase x s
    have := h s
    omega

theorem witness (e : Envelope p q b v off) (s : S)
    (best : ∀ t, v t - b t ≤ v s - b s) :
    ∃ x, off x s = 0 ∧ v s = p x ∧ b s = q x ∧
      (∀ y, p y - q y ≤ p x - q x) := by
  obtain ⟨x,hx,hu⟩ := e.realize s
  have hl := e.erase x s
  have hq := e.cut x s
  have h := (uniform_iff e (v s - b s)).mpr best
  have := h x
  refine ⟨x,hx,by omega,by omega,?_⟩
  intro y
  have := h y
  omega

/-- A matching on the baseline extends to a maximum matching preserving
the occupied baseline slots. Truncating that extension is enough. -/
theorem limit (r R B : Nat) (leR : r ≤ R) (exposure : Nat → Nat)
    (extend : ∀ t ≤ R - r, exposure t = r+t)
    (cap : ∀ t, exposure t ≤ R) (one : ∀ t, exposure t ≤ r+t) :
    (∀ t ≤ B, exposure t ≤ min R (r+B)) ∧
      ∃ t ≤ B, exposure t = min R (r+B) := by
  constructor
  · intro t ht
    have := cap t
    have := one t
    omega
  · refine ⟨min B (R-r),by omega,?_⟩
    rw [extend _ (by omega)]
    omega

#print axioms uniform_iff
#print axioms witness
#print axioms limit
end LossComparison
