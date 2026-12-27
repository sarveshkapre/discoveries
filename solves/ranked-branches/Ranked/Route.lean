import Ranked.Fresh
import Ranked.Parents

/-!
# Walking down a tree

A ray uses just one independent uniform mark per depth. Its address
at depth d depends only on marks with indices strictly less than d.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

section
variable (W : Address → Row) (U : ℕ → ℝ)

def walk : ℕ → Address
  | 0 => []
  | d+1 => walk d ++ [select (U d,W (walk d))]

def draw : Ray := fun d => select (U d,W (walk W U d))

theorem draw_prefix (d : ℕ) : prefixAt (draw W U) d = walk W U d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [prefixAt, List.ofFn_succ', List.concat_eq_append]
    change prefixAt (draw W U) d ++ [draw W U d] = _
    rw [ih]
    rfl

theorem draw_hit (v : Address) : visits (draw W U) v ↔ walk W U v.length = v := by
  rw [visits, draw_prefix]

theorem draw_next (v : Address) (j : ℕ) :
    visits (draw W U) (v++[j]) ↔
      visits (draw W U) v ∧ select (U v.length,W v) = j := by
  rw [draw_hit, draw_hit, List.length_append, List.length_singleton, walk]
  constructor
  · intro e
    obtain ⟨a,b⟩ := Parents.strip_last e
    rw [a] at b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    rw [a, b]

end

scoped instance addressSpace : MeasurableSpace Address := ⊤

scoped instance addressSingle : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Address → Row} {U : Ω → ℕ → ℝ}

theorem read_split (m : ∀ v, Measurable fun x => W x v)
    {A : Ω → Address} (s : Measurable A) : Measurable fun x => W x (A x) := by
  have e : Measurable fun p : Ω × Address => W p.1 p.2 :=
    measurable_from_prod_countable_left m
  exact e.comp (measurable_id.prodMk s)

theorem walk_meas (m : ∀ v, Measurable fun x => W x v) (d : ℕ)
    (a : ∀ i < d, Measurable fun x => U x i) :
    Measurable fun x => walk (W x) (U x) d := by
  induction d with
  | zero => exact measurable_const
  | succ d ih =>
    have h := ih fun i e => a i (Nat.lt_succ_of_lt e)
    have q := select_meas.comp ((a d (Nat.lt_succ_self d)).prodMk (read_split m h))
    exact (measurable_of_countable (fun p : Address × ℕ => p.1 ++ [p.2])).comp (h.prodMk q)

theorem draw_meas (m : ∀ v, Measurable fun x => W x v)
    (a : ∀ i, Measurable fun x => U x i) : Measurable fun x => draw (W x) (U x) :=
  measurable_pi_iff.mpr fun d => select_meas.comp ((a d).prodMk
    (read_split m (walk_meas m d fun i _ => a i)))

end
end Ranked
