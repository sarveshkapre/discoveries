import BasisPacking
import PrivateLabels
import MathlibExt.Geometry.Convex.Tverberg
import Mathlib.Tactic

/-! Affine Tverberg on distinct row indices, with one feature per attainable
observation of each forbidden view. This works even when feature vectors coincide. -/
namespace CsirmazAudit

open MathlibExt.Geometry.Convex.TverbergWanted

/-- The view-specific alphabets are allowed to have different sizes. -/
theorem finite_primal
    {Row Query : Type} [Fintype Row] [Fintype Query]
    {View : Query → Type} [∀ q, Fintype (View q)] [∀ q, DecidableEq (View q)]
    (obs : (q : Query) → Row → View q)
    (k : ℕ) (hk : 0 < k)
    (large : (Fintype.card (Σ q, View q) + 1) * (k - 1) + 1 ≤ Fintype.card Row) :
    ∃ dealer : Fin k → Dealer Row,
      (∀ s t i j, (dealer s).row i = (dealer t).row j → s = t) ∧
      (∀ s t q v, (∑ i : (dealer s).Seed,
                    if obs q ((dealer s).row i) = v then (dealer s).weight i else 0) =
                  (∑ j : (dealer t).Seed,
                    if obs q ((dealer t).row j) = v then (dealer t).weight j else 0)) := by
  classical
  let d := Fintype.card (Σ q, View q)
  let u := (d + 1) * (k - 1) + 1
  let rows : Fin u ↪ Row :=
    (Fin.castLEEmb large).trans (Fintype.equivFin Row).symm.toEmbedding
  let coord := Fintype.equivFin (Σ q, View q)
  let pts : Fin u → EuclideanSpace ℝ (Fin d) := fun i ↦
    WithLp.toLp 2 (fun c ↦
      let qv := coord.symm c
      if obs qv.1 (rows i) = qv.2 then 1 else 0)
  obtain ⟨part, x, disj, _, common⟩ := tverberg hk pts
  have choose_one (s : Fin k) : ∃ dealer : Dealer Row,
      (∀ i, ∃ j ∈ part s, rows j = dealer.row i) ∧
      (∀ q v, (∑ i : dealer.Seed, if obs q (dealer.row i) = v then dealer.weight i else 0) =
        x (coord ⟨q,v⟩)) := by
    obtain ⟨I, iFin, w, p, nonneg, total, mem, eq⟩ :=
      mem_convexHull_iff_exists_fintype.mp (common s)
    choose j inside eqj using mem
    let dealer : Dealer Row := ⟨I, iFin, w, rows ∘ j, nonneg, total⟩
    refine ⟨dealer, fun i ↦ ⟨j i, inside i, rfl⟩, ?_⟩
    intro q v
    let coordinate : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ y (coord ⟨q,v⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have eval := congrArg coordinate eq
    rw [map_sum] at eval
    change (∑ i : I, if obs q (rows (j i)) = v then w i else 0) = _
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) eval
    rw [← eqj i, map_smul]
    have coord_pts : coordinate (pts (j i)) = if obs q (rows (j i)) = v then 1 else 0 := by
      change (if obs (coord.symm (coord ⟨q,v⟩)).1 (rows (j i)) =
                 (coord.symm (coord ⟨q,v⟩)).2 then 1 else 0) = _
      rw [Equiv.symm_apply_apply]
    rw [coord_pts]
    split <;> simp_all
  choose dealer support equal_view using choose_one
  refine ⟨dealer, ?_, fun s t q v ↦ (equal_view s q v).trans (equal_view t q v).symm⟩
  intro s t i j eq
  by_contra different
  obtain ⟨a, ha, ra⟩ := support s i
  obtain ⟨b, hb, rb⟩ := support t j
  have same : a = b := rows.injective (ra.trans (eq.trans rb.symm))
  exact Set.disjoint_left.mp (disj s t different) ha (same ▸ hb)

#print axioms finite_primal
end CsirmazAudit
