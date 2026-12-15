import EventCuts

/-
  Exact n-ary acceptance-overlap factorization for finite independent pools.

  Each factor has its own outcome type, its own finite multiset of outcomes,
  and Boolean tests `overlap` and `same`. Cartesian enumeration models
  independent draws. `overlap` is an abstract, externally supplied test here:
  the application must establish that it means existence of a ciphertext
  accepted under both local public keys. This file does not assert that such
  a test or a witness is efficiently computable.
-/

namespace HybridKEM

universe u v

theorem total_append {Ω : Type u} (xs ys : List Ω) (f : Ω → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x rest ih =>
      simp only [List.cons_append, total_cons, ih]
      omega

theorem total_map {Ω : Type u} {A : Type v}
    (xs : List Ω) (f : Ω → A) (g : A → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [total, ih]

theorem total_flatMap {Ω : Type u} {A : Type v}
    (xs : List Ω) (f : Ω → List A) (g : A → Nat) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [total, total_append, ih]

theorem total_one_eq_length {Ω : Type u} (xs : List Ω) :
    total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [total, ih, Nat.add_comm]

@[simp] theorem indicator_and (a b : Bool) :
    indicator (a && b) = indicator a * indicator b := by
  cases a <;> cases b <;> rfl

/-- Natural-number product with empty product equal to one. -/
def product : List Nat → Nat
  | [] => 1
  | a :: rest => a * product rest

/-- A component experiment, allowing heterogeneous keypair sample spaces. -/
structure AcceptanceFactor where
  Outcome : Type u
  samples : List Outcome
  overlap : Outcome → Bool
  same : Outcome → Bool

/-- One sampled outcome for each factor. -/
def OutcomeTuple : List AcceptanceFactor.{u} → Type u
  | [] => PUnit
  | f :: rest => f.Outcome × OutcomeTuple rest

/-- The exact independent product pool, with all input multiplicities retained. -/
def productPool : (factors : List AcceptanceFactor.{u}) → List (OutcomeTuple factors)
  | [] => [PUnit.unit]
  | f :: rest => f.samples.flatMap
      (fun x => (productPool rest).map (fun xs => (x, xs)))

/-- All component predicates hold on their corresponding sampled outcomes. -/
def allFactorEvent
    (event : (f : AcceptanceFactor.{u}) → f.Outcome → Bool) :
    (factors : List AcceptanceFactor.{u}) → OutcomeTuple factors → Bool
  | [], _ => true
  | f :: rest, outcome =>
      event f outcome.1 && allFactorEvent event rest outcome.2

/--
  Exact count factorization for an arbitrary event in each independent factor.
  This permits different outcome types and different predicates at each index.
-/
theorem product_event_count
    (factors : List AcceptanceFactor.{u})
    (event : (f : AcceptanceFactor.{u}) → f.Outcome → Bool) :
    total (productPool factors)
        (fun outcome => indicator (allFactorEvent event factors outcome)) =
      product (factors.map (fun f => total f.samples
        (fun x => indicator (event f x)))) := by
  induction factors with
  | nil => rfl
  | cons f rest ih =>
      simp only [productPool, total_flatMap, List.map_cons, product]
      calc
        total f.samples (fun x =>
            total ((productPool rest).map (fun xs => (x, xs)))
              (fun outcome => indicator
                (allFactorEvent event (f :: rest) outcome))) =
          total f.samples (fun x =>
            indicator (event f x) *
              total (productPool rest)
                (fun xs => indicator (allFactorEvent event rest xs))) := by
          apply total_ext
          intro x hx
          rw [total_map]
          simp only [allFactorEvent, indicator_and]
          exact total_mul _ _ _
        _ = total f.samples (fun x => indicator (event f x)) *
              total (productPool rest)
                (fun xs => indicator (allFactorEvent event rest xs)) :=
          total_mul_right _ _ _
        _ = _ := by rw [ih]

/-- The denominator for uniform independent sampling is the product of sizes. -/
theorem product_pool_length (factors : List AcceptanceFactor.{u}) :
    (productPool factors).length = product (factors.map (fun f => f.samples.length)) := by
  have hall : ∀ outcome : OutcomeTuple factors,
      allFactorEvent (fun _ _ => true) factors outcome = true := by
    induction factors with
    | nil => intro outcome; rfl
    | cons f rest ih =>
        intro outcome
        simp [allFactorEvent, ih]
  have h := product_event_count factors (fun _ _ => true)
  have hleft :
      total (productPool factors)
          (fun outcome => indicator
            (allFactorEvent (fun _ _ => true) factors outcome)) =
        (productPool factors).length := by
    calc
      _ = total (productPool factors) (fun _ => 1) := by
        apply total_ext
        intro outcome ho
        rw [hall outcome]
        rfl
      _ = _ := total_one_eq_length _
  rw [hleft] at h
  simpa [total_one_eq_length] using h

/-- Intersecting local tests commutes with taking their conjunction. -/
theorem all_factor_and
    (factors : List AcceptanceFactor.{u})
    (left right : (f : AcceptanceFactor.{u}) → f.Outcome → Bool)
    (outcome : OutcomeTuple factors) :
    allFactorEvent (fun f x => left f x && right f x) factors outcome =
      (allFactorEvent left factors outcome && allFactorEvent right factors outcome) := by
  induction factors with
  | nil => rfl
  | cons f rest ih =>
      simp only [allFactorEvent, ih]
      cases left f outcome.1 <;> cases right f outcome.1 <;> simp

/-- All component pairs accept a common accepted ciphertext. -/
def overlapEvent (factors : List AcceptanceFactor.{u}) : OutcomeTuple factors → Bool :=
  allFactorEvent (fun f => f.overlap) factors

/-- The full public-key vector agrees. -/
def sameEvent (factors : List AcceptanceFactor.{u}) : OutcomeTuple factors → Bool :=
  allFactorEvent (fun f => f.same) factors

/-- All overlaps occur and at least one component public key differs. -/
def acceptanceWin (factors : List AcceptanceFactor.{u})
    (outcome : OutcomeTuple factors) : Bool :=
  overlapEvent factors outcome && !(sameEvent factors outcome)

/-- Every overlapping outcome is uniquely either winning or all-keys-equal. -/
theorem acceptance_partition (factors : List AcceptanceFactor.{u})
    (outcome : OutcomeTuple factors) :
    indicator (overlapEvent factors outcome) =
      indicator (acceptanceWin factors outcome) +
      indicator (allFactorEvent (fun f x => f.overlap x && f.same x) factors outcome) := by
  rw [all_factor_and]
  change indicator (overlapEvent factors outcome) =
    indicator (overlapEvent factors outcome && !(sameEvent factors outcome)) +
    indicator (overlapEvent factors outcome && sameEvent factors outcome)
  cases overlapEvent factors outcome <;> cases sameEvent factors outcome <;> rfl

/--
  Exact n-ary acceptance-overlap theorem (unnormalized).

  Win count = product of overlap counts - product of overlap-and-equality counts.
  It is a counting identity for independent component pools, not a computational
  reduction and not an assertion that finding overlap witnesses is efficient.
-/
theorem acceptance_overlap_factorization
    (factors : List AcceptanceFactor.{u}) :
    total (productPool factors) (fun outcome => indicator (acceptanceWin factors outcome)) =
      product (factors.map (fun f => total f.samples
        (fun x => indicator (f.overlap x)))) -
      product (factors.map (fun f => total f.samples
        (fun x => indicator (f.overlap x && f.same x)))) := by
  have hpartition :
      total (productPool factors) (fun outcome => indicator (overlapEvent factors outcome)) =
        total (productPool factors) (fun outcome => indicator (acceptanceWin factors outcome)) +
        total (productPool factors) (fun outcome => indicator
          (allFactorEvent (fun f x => f.overlap x && f.same x) factors outcome)) := by
    rw [← total_add]
    apply total_ext
    intro outcome ho
    exact acceptance_partition factors outcome
  unfold overlapEvent at hpartition
  rw [product_event_count, product_event_count] at hpartition
  omega

/-- Pointwise product acceptance is equivalent to componentwise acceptance
    witnesses, with no efficient witness-finding claim. -/
theorem exists_accepted_vector_iff
    {I : Type u} {C : I → Type v} (Accept : (i : I) → C i → Prop) :
    (∃ ciphertext : (i : I) → C i, ∀ i, Accept i (ciphertext i)) ↔
      ∀ i, ∃ c, Accept i c := by
  constructor
  · intro h i
    obtain ⟨ciphertext, hc⟩ := h
    exact ⟨ciphertext i, hc i⟩
  · intro h
    exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

#print axioms product_event_count
#print axioms product_pool_length
#print axioms acceptance_overlap_factorization
#print axioms exists_accepted_vector_iff

end HybridKEM
