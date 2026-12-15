/-
  Abstract equality-dependency closure for arbitrary-arity combiner analysis.

  Scope: deterministic, two-record relational consequences. Cryptographic
  assumptions, adversary games, computational reductions, and novelty are not
  encoded here. The proofs use Lean's kernel.

  The completeness direction constructs a two-row Boolean countermodel.
  Its Boolean characteristic function uses classical proposition decidability.
-/

namespace HybridKEM

universe u v

/-- A collection of rules: each rule has a set of premises and one conclusion. -/
def Rules (V : Type u) := (V → Prop) → V → Prop

/-- The least set containing `seed` and closed under the supplied rules. -/
inductive Derives {V : Type u} (rules : Rules V) (seed : V → Prop) : V → Prop
  | base {a : V} : seed a → Derives rules seed a
  | step {premise : V → Prop} {a : V} :
      rules premise a →
      (∀ b, premise b → Derives rules seed b) →
      Derives rules seed a

/-- The two records agree on every coordinate in `s`. -/
def Agree {V : Type u} {Value : V → Type v}
    (x y : (a : V) → Value a) (s : V → Prop) : Prop :=
  ∀ a, s a → x a = y a

/-- A pair of records satisfies every equality-dependency rule. -/
def Respects {V : Type u} {Value : V → Type v}
    (rules : Rules V) (x y : (a : V) → Value a) : Prop :=
  ∀ premise a, rules premise a → Agree x y premise → x a = y a

/-- Closure is sound for every dependent value type and every record pair. -/
theorem derives_sound {V : Type u} {Value : V → Type v}
    {rules : Rules V} {seed : V → Prop}
    {x y : (a : V) → Value a}
    (hrules : Respects rules x y) (hseed : Agree x y seed)
    {a : V} (ha : Derives rules seed a) : x a = y a := by
  induction ha with
  | base h => exact hseed _ h
  | step hr hp ih => exact hrules _ _ hr ih

/-- Any closed set containing the seeds contains their derivable closure. -/
theorem derives_least {V : Type u} {rules : Rules V}
    {seed closed : V → Prop}
    (hseed : ∀ a, seed a → closed a)
    (hclosed : ∀ premise a, rules premise a →
      (∀ b, premise b → closed b) → closed a)
    {a : V} (ha : Derives rules seed a) : closed a := by
  induction ha with
  | base h => exact hseed _ h
  | step hr hp ih => exact hclosed _ _ hr ih

/-- Derivation is monotone in the seed coordinates. -/
theorem derives_mono {V : Type u} {rules : Rules V} {s t : V → Prop}
    (hst : ∀ a, s a → t a) {a : V} (ha : Derives rules s a) :
    Derives rules t a := by
  exact derives_least
    (fun b hb => Derives.base (hst b hb))
    (fun _ _ hr hp => Derives.step hr hp) ha

/-- Re-closing an already closed seed set adds nothing. -/
theorem derives_idempotent {V : Type u} {rules : Rules V}
    {seed : V → Prop} {a : V} :
    Derives rules (Derives rules seed) a ↔ Derives rules seed a := by
  constructor
  · exact derives_least (fun _ h => h) (fun _ _ hr hp => Derives.step hr hp)
  · exact Derives.base

/-- A deterministic rule forward soundness theorem for multiple targets. -/
theorem target_binding {V : Type u} {Value : V → Type v}
    {rules : Rules V} {seed target : V → Prop}
    {x y : (a : V) → Value a}
    (hrules : Respects rules x y) (hseed : Agree x y seed)
    (hcoverage : ∀ a, target a → Derives rules seed a) :
    Agree x y target := by
  intro a ha
  exact derives_sound hrules hseed (hcoverage a ha)

private def zeroRow {V : Type u} : V → Bool := fun _ => false

private noncomputable def splitRow {V : Type u}
    (rules : Rules V) (seed : V → Prop) : V → Bool :=
  fun a => @ite Bool (Derives rules seed a) (Classical.propDecidable _) false true

private theorem splitRow_eq_iff {V : Type u}
    (rules : Rules V) (seed : V → Prop) (a : V) :
    zeroRow a = splitRow rules seed a ↔ Derives rules seed a := by
  classical
  by_cases h : Derives rules seed a <;> simp [zeroRow, splitRow, h]

private theorem countermodel_respects {V : Type u}
    (rules : Rules V) (seed : V → Prop) :
    Respects rules zeroRow (splitRow rules seed) := by
  intro premise a hr hp
  apply (splitRow_eq_iff rules seed a).2
  apply Derives.step hr
  intro b hb
  exact (splitRow_eq_iff rules seed b).1 (hp b hb)

private theorem countermodel_agrees_seed {V : Type u}
    (rules : Rules V) (seed : V → Prop) :
    Agree zeroRow (splitRow rules seed) seed := by
  intro a ha
  exact (splitRow_eq_iff rules seed a).2 (Derives.base ha)

/--
  Exact two-row countermodel: every non-derivable target has Boolean records
  satisfying all local dependency rules and agreeing on all seeds, while
  disagreeing at that target.
-/
theorem countermodel_of_not_derivable {V : Type u}
    (rules : Rules V) (seed : V → Prop) (a : V)
    (hnot : ¬ Derives rules seed a) :
    ∃ x y : V → Bool,
      Respects rules x y ∧ Agree x y seed ∧ x a ≠ y a := by
  refine ⟨zeroRow, splitRow rules seed, countermodel_respects rules seed,
    countermodel_agrees_seed rules seed, ?_⟩
  intro heq
  exact hnot ((splitRow_eq_iff rules seed a).1 heq)

/--
  Soundness and completeness: a target is forced by equality-dependency rules
  exactly when it is in their least closure. This is an abstract relational
  theorem, not a computational cryptographic security theorem.
-/
theorem derivable_iff_universal_binding {V : Type u}
    (rules : Rules V) (seed : V → Prop) (a : V) :
    Derives rules seed a ↔
      ∀ x y : V → Bool, Respects rules x y → Agree x y seed → x a = y a := by
  constructor
  · intro ha x y hr hs
    exact derives_sound hr hs ha
  · intro h
    apply (splitRow_eq_iff rules seed a).1
    exact h zeroRow (splitRow rules seed)
      (countermodel_respects rules seed)
      (countermodel_agrees_seed rules seed)

/-- A failed binding conclusion gives an explicit violated local rule. -/
theorem failure_extracts_rule {V : Type u} {Value : V → Type v}
    {rules : Rules V} {seed : V → Prop}
    {x y : (a : V) → Value a} {a : V}
    (hderive : Derives rules seed a) (hseed : Agree x y seed)
    (hne : x a ≠ y a) :
    ∃ premise b, rules premise b ∧ Agree x y premise ∧ x b ≠ y b := by
  classical
  by_cases hex : ∃ premise b, rules premise b ∧ Agree x y premise ∧ x b ≠ y b
  · exact hex
  · exfalso
    apply hne
    apply derives_sound (rules := rules) (seed := seed) ?_ hseed hderive
    intro premise b hr hp
    apply Classical.byContradiction
    intro hneq
    exact hex ⟨premise, b, hr, hp, hneq⟩

#print axioms derives_sound
#print axioms countermodel_of_not_derivable
#print axioms derivable_iff_universal_binding
#print axioms failure_extracts_rule

end HybridKEM
