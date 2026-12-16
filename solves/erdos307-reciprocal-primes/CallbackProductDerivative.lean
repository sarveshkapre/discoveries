import Mathlib

/-!
# Source-shaped callback product/derivative fold

The terminal callback scans the support once.  For each selected value it
updates

`mPrime = mPrime * value + m; m = m * value`

and performs the same update on `bPrime,b` for each omitted value.  This file
proves that fold computes the exact product and squarefree product derivative,
even when the selected and omitted updates are interleaved.
-/

namespace Erdos307CallbackFold

/-- Product and arithmetic-derivative state used by one callback side. -/
structure ProductDerivative where
  product : ℕ
  derivative : ℕ
deriving DecidableEq

@[ext]
theorem ProductDerivative.ext
    (left right : ProductDerivative)
    (productEq : left.product = right.product)
    (derivativeEq : left.derivative = right.derivative) :
    left = right := by
  cases left
  cases right
  simp_all

def initial : ProductDerivative := ⟨1, 0⟩

/-- Exact update order used by the Go callback. -/
def step (state : ProductDerivative) (value : ℕ) : ProductDerivative :=
  ⟨state.product * value,
    state.derivative * value + state.product⟩

/-- Squarefree product derivative written directly on an ordered list. -/
def listDerivative : List ℕ → ℕ
  | [] => 0
  | value :: values =>
      value * listDerivative values + values.prod

/-- General fold invariant, including arbitrary incoming product/derivative
state. -/
theorem foldl_step_eq
    (state : ProductDerivative) (values : List ℕ) :
    values.foldl step state =
      ⟨state.product * values.prod,
        state.derivative * values.prod +
          state.product * listDerivative values⟩ := by
  induction values generalizing state with
  | nil =>
      simp [listDerivative]
  | cons value values inductionHypothesis =>
      rw [List.foldl_cons, inductionHypothesis]
      apply ProductDerivative.ext <;>
        simp [step, listDerivative] <;>
        ring

def run (values : List ℕ) : ProductDerivative :=
  values.foldl step initial

theorem run_product (values : List ℕ) :
    (run values).product = values.prod := by
  rw [run, foldl_step_eq]
  simp [initial]

theorem run_derivative (values : List ℕ) :
    (run values).derivative = listDerivative values := by
  rw [run, foldl_step_eq]
  simp [initial]

/-- Both independent callback sides while scanning one interleaved support
stream. `true` marks a selected value and `false` an omitted value. -/
structure PartitionState where
  selected : ProductDerivative
  omitted : ProductDerivative
deriving DecidableEq

def partitionInitial : PartitionState := ⟨initial, initial⟩

def partitionStep
    (state : PartitionState) (entry : Bool × ℕ) : PartitionState :=
  if entry.1 then
    ⟨step state.selected entry.2, state.omitted⟩
  else
    ⟨state.selected, step state.omitted entry.2⟩

def selectedValues (stream : List (Bool × ℕ)) : List ℕ :=
  stream.filterMap fun entry =>
    if entry.1 then some entry.2 else none

def omittedValues (stream : List (Bool × ℕ)) : List ℕ :=
  stream.filterMap fun entry =>
    if entry.1 then none else some entry.2

theorem partition_fold_selected
    (state : PartitionState) (stream : List (Bool × ℕ)) :
    (stream.foldl partitionStep state).selected =
      (selectedValues stream).foldl step state.selected := by
  induction stream generalizing state with
  | nil => rfl
  | cons entry stream inductionHypothesis =>
      rcases entry with ⟨flag, value⟩
      cases flag <;>
        simp [partitionStep, selectedValues,
          inductionHypothesis]

theorem partition_fold_omitted
    (state : PartitionState) (stream : List (Bool × ℕ)) :
    (stream.foldl partitionStep state).omitted =
      (omittedValues stream).foldl step state.omitted := by
  induction stream generalizing state with
  | nil => rfl
  | cons entry stream inductionHypothesis =>
      rcases entry with ⟨flag, value⟩
      cases flag <;>
        simp [partitionStep, omittedValues,
          inductionHypothesis]

def partitionRun (stream : List (Bool × ℕ)) : PartitionState :=
  stream.foldl partitionStep partitionInitial

theorem partitionRun_selected (stream : List (Bool × ℕ)) :
    (partitionRun stream).selected = run (selectedValues stream) := by
  simpa [partitionRun, partitionInitial, run] using
    partition_fold_selected partitionInitial stream

theorem partitionRun_omitted (stream : List (Bool × ℕ)) :
    (partitionRun stream).omitted = run (omittedValues stream) := by
  simpa [partitionRun, partitionInitial, run] using
    partition_fold_omitted partitionInitial stream

/-- Unbounded exact equality represented by the callback state before the
separate wrapping semantics are applied. -/
def exactAccepts (stream : List (Bool × ℕ)) : Prop :=
  let state := partitionRun stream
  state.selected.product * state.selected.product +
      state.selected.derivative * state.omitted.derivative =
    state.selected.product * state.omitted.product

/-- End-to-end arithmetic meaning of the source-shaped callback fold. -/
theorem exactAccepts_iff_exact_products_and_derivatives
    (stream : List (Bool × ℕ)) :
    exactAccepts stream ↔
      (selectedValues stream).prod ^ 2 +
          listDerivative (selectedValues stream) *
            listDerivative (omittedValues stream) =
        (selectedValues stream).prod *
          (omittedValues stream).prod := by
  simp only [exactAccepts]
  rw [partitionRun_selected, partitionRun_omitted]
  simp only [run_product, run_derivative, pow_two]

/-- Reduce both callback accumulators to a fixed unsigned-word modulus. -/
def reduceState (modulus : ℕ) (state : ProductDerivative) :
    ProductDerivative :=
  ⟨state.product % modulus, state.derivative % modulus⟩

/-- One source-shaped wrapping update. Go `uint64` arithmetic corresponds to
this operation with modulus `2^64`. -/
def wrappedStep
    (modulus : ℕ) (state : ProductDerivative) (value : ℕ) :
    ProductDerivative :=
  ⟨(state.product * value) % modulus,
    (state.derivative * value + state.product) % modulus⟩

theorem wrappedStep_reduceState
    (modulus : ℕ) (state : ProductDerivative) (value : ℕ) :
    wrappedStep modulus (reduceState modulus state) value =
      reduceState modulus (step state value) := by
  ext <;>
    simp [wrappedStep, reduceState, step, Nat.add_mod, Nat.mul_mod]

/-- Reducing after every update produces exactly the reduction of the
unbounded natural-number fold. -/
theorem foldl_wrappedStep_eq_reduceState
    (modulus : ℕ) (state : ProductDerivative) (values : List ℕ) :
    values.foldl (wrappedStep modulus) (reduceState modulus state) =
      reduceState modulus (values.foldl step state) := by
  induction values generalizing state with
  | nil => rfl
  | cons value values inductionHypothesis =>
      rw [List.foldl_cons, wrappedStep_reduceState,
        inductionHypothesis]
      rfl

def wrappedRun (modulus : ℕ) (values : List ℕ) : ProductDerivative :=
  values.foldl (wrappedStep modulus) (reduceState modulus initial)

theorem wrappedRun_eq_reduceState
    (modulus : ℕ) (values : List ℕ) :
    wrappedRun modulus values = reduceState modulus (run values) := by
  exact foldl_wrappedStep_eq_reduceState modulus initial values

/-- The literal equality tested in fixed-width arithmetic after the selected
and omitted streams have been classified. -/
def wrappedAccepts
    (modulus : ℕ) (selected omitted : List ℕ) : Prop :=
  let selectedState := wrappedRun modulus selected
  let omittedState := wrappedRun modulus omitted
  (selectedState.product * selectedState.product +
      selectedState.derivative * omittedState.derivative) % modulus =
    (selectedState.product * omittedState.product) % modulus

/-- Soundness direction required by the zero-pass certificate: any exact
integer return equation must pass the wrapping callback for every modulus. -/
theorem exact_products_and_derivatives_imply_wrappedAccepts
    (modulus : ℕ) (selected omitted : List ℕ)
    (exactEquation :
      selected.prod ^ 2 +
          listDerivative selected * listDerivative omitted =
        selected.prod * omitted.prod) :
    wrappedAccepts modulus selected omitted := by
  have reducedEquation := congrArg (fun value : ℕ => value % modulus)
    exactEquation
  rw [wrappedAccepts, wrappedRun_eq_reduceState,
    wrappedRun_eq_reduceState]
  simpa [reduceState, run_product, run_derivative, pow_two,
    Nat.add_mod, Nat.mul_mod] using reducedEquation

def uint64Modulus : ℕ := 2 ^ 64

/-- Production specialization: every exact return passes the Go `uint64`
modulo-`2^64` equality. The converse is intentionally not claimed. -/
theorem exact_products_and_derivatives_imply_uint64_callback
    (selected omitted : List ℕ)
    (exactEquation :
      selected.prod ^ 2 +
          listDerivative selected * listDerivative omitted =
        selected.prod * omitted.prod) :
    wrappedAccepts uint64Modulus selected omitted :=
  exact_products_and_derivatives_imply_wrappedAccepts
    uint64Modulus selected omitted exactEquation

/-- The same two accumulators in Lean's concrete 64-bit unsigned type. -/
structure UInt64ProductDerivative where
  product : UInt64
  derivative : UInt64
deriving DecidableEq

def uint64Initial : UInt64ProductDerivative := ⟨1, 0⟩

def uint64Step
    (state : UInt64ProductDerivative) (value : UInt64) :
    UInt64ProductDerivative :=
  ⟨state.product * value,
    state.derivative * value + state.product⟩

def UInt64ProductDerivative.toNatural
    (state : UInt64ProductDerivative) : ProductDerivative :=
  ⟨state.product.toNat, state.derivative.toNat⟩

/-- Lean `UInt64` executes exactly the natural wrapping update modulo
`2^64`. -/
theorem uint64Step_toNatural
    (state : UInt64ProductDerivative) (value : UInt64) :
    (uint64Step state value).toNatural =
      wrappedStep uint64Modulus state.toNatural value.toNat := by
  ext <;>
    simp [uint64Step, UInt64ProductDerivative.toNatural, wrappedStep,
      uint64Modulus, Nat.add_mod, Nat.mul_mod]

theorem foldl_uint64Step_toNatural
    (state : UInt64ProductDerivative) (values : List UInt64) :
    (values.foldl uint64Step state).toNatural =
      (values.map UInt64.toNat).foldl
        (wrappedStep uint64Modulus) state.toNatural := by
  induction values generalizing state with
  | nil => rfl
  | cons value values inductionHypothesis =>
      rw [List.foldl_cons, inductionHypothesis]
      simp only [List.map_cons, List.foldl_cons,
        uint64Step_toNatural]

def uint64Run (values : List UInt64) : UInt64ProductDerivative :=
  values.foldl uint64Step uint64Initial

theorem uint64Run_toNatural (values : List UInt64) :
    (uint64Run values).toNatural =
      wrappedRun uint64Modulus (values.map UInt64.toNat) := by
  rw [uint64Run, foldl_uint64Step_toNatural]
  rfl

/-- Literal equality on Lean's `UInt64`, mirroring the production callback
after selection has been classified. -/
def uint64Accepts (selected omitted : List UInt64) : Prop :=
  let selectedState := uint64Run selected
  let omittedState := uint64Run omitted
  selectedState.product * selectedState.product +
      selectedState.derivative * omittedState.derivative =
    selectedState.product * omittedState.product

/-- End-to-end fixed-width soundness: an exact equation on the represented
positive values necessarily passes the concrete `UInt64` callback. -/
theorem exact_products_and_derivatives_imply_concrete_uint64_callback
    (selected omitted : List UInt64)
    (exactEquation :
      (selected.map UInt64.toNat).prod ^ 2 +
          listDerivative (selected.map UInt64.toNat) *
            listDerivative (omitted.map UInt64.toNat) =
        (selected.map UInt64.toNat).prod *
          (omitted.map UInt64.toNat).prod) :
    uint64Accepts selected omitted := by
  have wrapped :=
    exact_products_and_derivatives_imply_uint64_callback
      (selected.map UInt64.toNat) (omitted.map UInt64.toNat) exactEquation
  have selectedProduct :
      (uint64Run selected).product.toNat =
        (wrappedRun uint64Modulus
          (selected.map UInt64.toNat)).product :=
    congrArg ProductDerivative.product (uint64Run_toNatural selected)
  have selectedDerivative :
      (uint64Run selected).derivative.toNat =
        (wrappedRun uint64Modulus
          (selected.map UInt64.toNat)).derivative :=
    congrArg ProductDerivative.derivative (uint64Run_toNatural selected)
  have omittedProduct :
      (uint64Run omitted).product.toNat =
        (wrappedRun uint64Modulus
          (omitted.map UInt64.toNat)).product :=
    congrArg ProductDerivative.product (uint64Run_toNatural omitted)
  have omittedDerivative :
      (uint64Run omitted).derivative.toNat =
        (wrappedRun uint64Modulus
          (omitted.map UInt64.toNat)).derivative :=
    congrArg ProductDerivative.derivative (uint64Run_toNatural omitted)
  unfold uint64Accepts
  apply UInt64.ext
  simp only [UInt64.toNat_add, UInt64.toNat_mul]
  rw [selectedProduct, selectedDerivative, omittedProduct,
    omittedDerivative]
  simpa [wrappedAccepts,
    uint64Modulus, Nat.add_mod, Nat.mul_mod] using wrapped

end Erdos307CallbackFold
