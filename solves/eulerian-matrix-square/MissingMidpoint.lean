import UniquePair

/-! This formalizes only the midpoint requirement at n=352.
    No conclusion about roots of the Eulerian square is assumed or inferred. -/
namespace MissingMidpoint
open Real UniquePair SeamLogs

def seam (u : ℝ) := 1.95*√352 ≤ u ∧ u ≤ 2*√352
def inside (u : ℝ) := 1.95*√352 < u ∧ u < √(0.85*352*log 352)

/-- The interval has a fixed maximizing index on its interior. It contains
    every interior strip point with that index as unique maximizer.
    No rule for allocating ties at the boundary is needed. -/
def plateau (d : ℕ) (a b : ℝ) :=
  a < b ∧ (∀ u, a < u → u < b → wins d u) ∧
    (∀ u, inside u → (∀ k, wins k u ↔ k=d) → a ≤ u ∧ u ≤ b)

theorem no_midpoint (d : ℕ) (a b : ℝ) (h : plateau d a b) :
    ¬ seam ((a+b)/2) := by
  rintro ⟨l,r⟩
  obtain ⟨minl,maxr,top⟩ := window
  obtain ⟨ab,constant,all⟩ := h
  have eq : d=16 :=
    (UniquePair.index (u:=(a+b)/2) (by linarith) (by linarith) d).mp
      (constant _ (by linarith) (by linarith))
  subst d
  have strip : inside 39 := by
    have pos := Real.sqrt_nonneg 352
    exact ⟨by linarith,top⟩
  have endpt := (all 39 strip (UniquePair.index (by norm_num) le_rfl)).2
  have left : 36.2 ≤ a := by
    by_contra! t
    exact bottom 36.2 le_rfl (constant 36.2 t (by linarith))
  linarith

/-- In particular this applies to the full closed winning interval,
    and to the winning interval clipped at the ends of Regime IIIa. -/
theorem closed (d : ℕ) (a b : ℝ) (ab : a < b) (domain : ℝ → Prop)
    (contains : ∀ u, inside u → domain u)
    (h : ∀ u, (a ≤ u ∧ u ≤ b) ↔ domain u ∧ wins d u) :
    ¬ seam ((a+b)/2) := by
  apply no_midpoint d
  refine ⟨ab,?_,?_⟩
  · exact fun u l r => ((h u).mp ⟨l.le,r.le⟩).2
  · exact fun u hu hu' => (h u).mpr ⟨contains u hu,(hu' d).mpr rfl⟩

#print axioms no_midpoint
#print axioms closed
end MissingMidpoint
