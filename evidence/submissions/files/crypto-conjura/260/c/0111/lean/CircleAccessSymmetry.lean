import CircleAccess
import CircleInformation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Perm.Basic

namespace CircleAccessSymmetry

open scoped BigOperators
open CircleInformation

open CircleAccess

theorem coalition_or (a b : ℕ) : coalition (a ||| b) = coalition a ∪ coalition b := by
  ext i
  simp [coalition, Nat.testBit_or]

abbrev Move := Bool × Fin 7

def moved (t : Move) (i : Fin 8) : Fin 8 :=
  if i.val < 7 then
    ⟨(t.2.val + (if t.1 then 7 - i.val else i.val)) % 7,
      (Nat.mod_lt _ (by decide : 0 < 7)).trans (by decide)⟩
  else 7

private theorem movedInjective : ∀ t : Move, Function.Injective (moved t) := by
  decide +kernel

def movedEmbedding (t : Move) : Fin 8 ↪ Fin 8 := ⟨moved t, movedInjective t⟩

def movedMask (t : Move) (m : ℕ) : ℕ := CircleAccess.relabel m t.2.val t.1

private theorem movedSmall : ∀ (t : Move) (m : Fin 128), movedMask t m.val < 128 := by
  decide +kernel

private theorem movedQualified : ∀ (t : Move) (m : Fin 128),
    CircleAccess.qualified (movedMask t m.val) = CircleAccess.qualified m.val := by
  decide +kernel

private theorem movedCoalition : ∀ (t : Move) (m : Fin 128),
    (coalition m.val).map (movedEmbedding t) = coalition (movedMask t m.val) := by
  decide +kernel

private theorem movedJoint : ∀ (t : Move) (m : Fin 128),
    (coalition (m.val + 128)).map (movedEmbedding t) = coalition (movedMask t m.val + 128) := by
  decide +kernel

private theorem movedSecret : ∀ t : Move,
    (coalition 128).map (movedEmbedding t) = coalition 128 := by
  decide +kernel

private def moves : List Move :=
  ((List.finRange 7).map fun k => (false, k)) ++ ((List.finRange 7).map fun k => (true, k))

private theorem movedPerm : ∀ m : Fin 128,
    List.Perm (moves.map fun t => movedMask t m.val)
      (moves.map fun t => movedMask t (CircleAccess.orbit m.val)) := by
  decide +kernel

noncomputable def sym (h : Finset (Fin 8) → ℝ) (s : Finset (Fin 8)) : ℝ :=
  ∑ t : Move, h (s.map (movedEmbedding t))

theorem sym_shannon (h : Finset (Fin 8) → ℝ) (hh : IsShannon h) : IsShannon (sym h) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sym, hh.zero]
  · intro s t hst
    exact Finset.sum_le_sum (fun m _ => hh.mono (Finset.map_subset_map.mpr hst))
  · intro s t
    simp only [sym, Finset.map_union, Finset.map_inter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun m _ => hh.submodular _ _)

theorem sym_orbit (h : Finset (Fin 8) → ℝ) (m : Fin 128) :
    sym h (coalition m.val) = sym h (coalition (CircleAccess.orbit m.val)) := by
  have hb : CircleAccess.orbit m.val < 128 :=
    (by decide +kernel : ∀ j : Fin 128, CircleAccess.orbit j.val < 128) m
  have hc (t : Move) : (coalition (CircleAccess.orbit m.val)).map (movedEmbedding t) =
      coalition (movedMask t (CircleAccess.orbit m.val)) := movedCoalition t ⟨_,hb⟩
  have huniv : moves.toFinset = (Finset.univ : Finset Move) := by decide
  have hnd : moves.Nodup := by decide
  simp only [sym, movedCoalition, hc, ← huniv, List.sum_toFinset _ hnd]
  exact ((movedPerm m).map (fun mask => h (coalition mask))).sum_eq

/-- The sum can be kept unnormalized throughout the homogeneous certificate. -/
theorem sym_secret (h : Finset (Fin 8) → ℝ) :
    sym h (coalition 128) = 14 * h (coalition 128) := by
  simp [sym, movedSecret, nsmul_eq_mul]

private theorem movedSingleton : ∀ t : Move, ∃ i : Fin 8,
    i.val < 7 ∧ (coalition 1).map (movedEmbedding t) = {i} := by
  decide +kernel

theorem sym_share_le (h : Finset (Fin 8) → ℝ) (s : ℝ)
    (hs : ∀ i : Fin 8, i.val < 7 → h {i} ≤ s) : sym h (coalition 1) ≤ 14 * s := by
  have each (t : Move) : h ((coalition 1).map (movedEmbedding t)) ≤ s := by
    obtain ⟨i,hi,hi'⟩ := movedSingleton t
    rw [hi']
    exact hs i hi
  calc
    _ ≤ ∑ _ : Move, s := Finset.sum_le_sum (fun t _ => each t)
    _ = _ := by simp [nsmul_eq_mul]

/-- The exact equalities for adjoining the secret to a coalition. -/
def ExactAccess (h : Finset (Fin 8) → ℝ) : Prop :=
  ∀ m : Fin 128, h (coalition (m.val + 128)) =
    h (coalition m.val) + if CircleAccess.qualified m.val then 0 else h (coalition 128)

theorem sym_access (h : Finset (Fin 8) → ℝ) (ha : ExactAccess h) : ExactAccess (sym h) := by
  intro m
  have row (t : Move) :
      h (coalition (movedMask t m.val + 128)) =
        h (coalition (movedMask t m.val)) +
          if CircleAccess.qualified m.val then 0 else h (coalition 128) := by
    have hh := ha ⟨movedMask t m.val, movedSmall t m⟩
    change h (coalition (movedMask t m.val + 128)) =
      h (coalition (movedMask t m.val)) +
      (if CircleAccess.qualified (movedMask t m.val) then 0 else h (coalition 128)) at hh
    simpa only [movedQualified] using hh
  by_cases hq : CircleAccess.qualified m.val = true
  · simp [sym, movedJoint, movedCoalition, row, hq]
  · simp [sym, movedJoint, movedCoalition, movedSecret, row, hq, Finset.sum_add_distrib]

def sampleSlack (h : Finset (Fin 8) → ℝ) (a b c d e t : Finset (Fin 8)) : ℝ :=
  cmi h a d t + 3 * (cmi h a c t + cmi h b e (c ∪ t) + cmi h a d (c ∪ (e ∪ t))) +
    6 * cmi h b d (a ∪ t) + 10 * cmi h b a (d ∪ t) - 4 * cmi h a b t

def ValidSampleSlack (h : Finset (Fin 8) → ℝ) : Prop :=
  ∀ a b c d e t, 0 ≤ sampleSlack h a b c d e t

private theorem cmi_sum (h : Finset (Fin 8) → ℝ) (a b t : Finset (Fin 8)) :
    cmi (sym h) a b t =
      ∑ m : Move, cmi h (a.map (movedEmbedding m)) (b.map (movedEmbedding m)) (t.map (movedEmbedding m)) := by
  simp only [cmi, sym, Finset.map_union, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem sym_sample (h : Finset (Fin 8) → ℝ) (hh : ValidSampleSlack h) :
    ValidSampleSlack (sym h) := by
  intro a b c d e t
  simp only [sampleSlack, cmi_sum, Finset.map_union, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg (fun m _ => hh _ _ _ _ _ _)

#print axioms sym_shannon
#print axioms sym_orbit
#print axioms sym_access
#print axioms sym_sample

end CircleAccessSymmetry
