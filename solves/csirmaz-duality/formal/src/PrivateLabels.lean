import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic

/-! A finite dealer obtained from common convex-hull membership. Each label may
use its own finite randomness and real distribution. The Tverberg partition and
type-class estimates are outside this file. -/
namespace CsirmazAudit

structure Dealer (Row : Type) where
  Seed : Type
  finiteSeed : Fintype Seed
  weight : Seed → ℝ
  row : Seed → Row
  nonneg : ∀ i, 0 ≤ weight i
  normalized : (@Finset.univ Seed finiteSeed).sum weight = 1

attribute [instance] Dealer.finiteSeed

variable {Row Label Query View : Type}

noncomputable def feature [DecidableEq View] (observe : Query → Row → View) (x : Row)
    (qv : Query × View) : ℝ := if observe qv.1 x = qv.2 then 1 else 0

/-- A common point in the hulls of the indicator vectors gives normalized
conditional distributions. Each observation has exactly the same probability for
every label, and every sampled row belongs to its prescribed part. -/
theorem private_dealers [DecidableEq View] (observe : Query → Row → View)
    (part : Label → Set Row) (point : Query × View → ℝ)
    (common : ∀ s, point ∈ convexHull ℝ ((feature observe) '' (part s))) :
    ∃ D : Label → Dealer Row,
      (∀ s i, (D s).row i ∈ part s) ∧
      (∀ s q v, (∑ i : (D s).Seed, if observe q ((D s).row i) = v
                then (D s).weight i else 0) = point (q,v)) := by
  classical
  have one (s : Label) : ∃ d : Dealer Row, (∀ i, d.row i ∈ part s) ∧
      (∀ q v, (∑ i : d.Seed, if observe q (d.row i) = v then d.weight i else 0) =
        point (q,v)) := by
    obtain ⟨ι, fi, w, z, hw, hn, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp (common s)
    choose row hr eq using hz
    let d : Dealer Row := ⟨ι, fi, w, row, hw, hn⟩
    refine ⟨d, hr, ?_⟩
    intro q v
    change (∑ i : ι, if observe q (row i) = v then w i else 0) = point (q,v)
    have he' := congrFun he (q,v)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he'
    calc
      _ = ∑ i : ι, w i * z i (q,v) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← eq i]
        by_cases hv : observe q (row i) = v <;> simp [feature, hv]
      _ = _ := he'
  choose D hp hm using one
  exact ⟨D, hp, hm⟩

/-- Injectivity of a qualified view recovers the label on all generated rows. -/
theorem label_recovery {Obs : Type} (view : Row → Obs) (injective : Function.Injective view)
    (part : Label → Set Row) (disj : ∀ s t, s ≠ t → Disjoint (part s) (part t))
    (D : Label → Dealer Row) (inside : ∀ s i, (D s).row i ∈ part s)
    {s t : Label} (i : (D s).Seed) (j : (D t).Seed)
    (same : view ((D s).row i) = view ((D t).row j)) : s = t := by
  by_contra h
  exact Set.disjoint_left.mp (disj s t h) (inside s i) (injective same ▸ inside t j)

#print axioms private_dealers
#print axioms label_recovery
end CsirmazAudit
