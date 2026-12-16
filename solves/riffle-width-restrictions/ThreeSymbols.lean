import RiffleRank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open PEqualNP.RiffleRank
namespace PackedRiffle

private def unit (F : Type) [Field F] (i a : Fin 3) : F := if a = i then 1 else 0
private def sg (F : Type) [Field F] (i b c : Fin 3) : F :=
  if c = i then (if b = i then 1 else -1) else 0
private def hits (F : Type) [Field F] (i j b c : Fin 3) : F :=
  if (b = i ∧ c = j) ∨ (b = j ∧ c = i) then 1 else 0

/-- Three singleton vectors and the three pair sums provide the six terms. -/
theorem three_symbol_upper (F : Type) [Field F] : RiffleRankLe 6 (pairId (Fin 3) F) := by
  let A : Fin 6 → Fin 3 → F := ![unit F 0, unit F 1, unit F 2,
    fun a => unit F 0 a + unit F 1 a, fun a => unit F 0 a + unit F 2 a,
    fun a => unit F 1 a + unit F 2 a]
  let C : Fin 6 → Fin 3 → Fin 3 → F := ![sg F 0, sg F 1, sg F 2,
    hits F 0 1, hits F 0 2, hits F 1 2]
  let D : Fin 6 → Fin 3 → Fin 3 → F := ![fun _ => unit F 0, fun _ => unit F 1,
    fun _ => unit F 2, hits F 0 1, hits F 0 2, hits F 1 2]
  refine ⟨fun u a b c d => A u a * C u b c * D u b d,
    fun _ => ⟨_, _, _, fun _ _ _ _ => rfl⟩, ?_⟩
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [A, C, D, Fin.sum_univ_succ, pairId, sg, unit, hits, Matrix.cons_val_succ]

#print axioms three_symbol_upper
end PackedRiffle
