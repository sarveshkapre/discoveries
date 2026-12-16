import SeedExposure

/-
  Arbitrary-arity deterministic core for a filtered-ciphertext hash combiner.

  The hash input contains the entire component shared-key vector, exactly the
  selected component ciphertext coordinates, and a context value. The typed
  structure models an injective, canonical encoding; a concrete encoding must
  establish that property separately.

  Full ciphertext inclusion extracts a literal hash collision from any pair
  of differing ciphertext vectors with equal combined outputs. Omitting an
  index permits any local same-shared-key collision at that index to lift
  through the combiner with identical hash inputs. The seed-exposure wrapper
  provides a concrete deterministic source of such a local collision.

  These are deterministic statements for any index type, not formalizations
  of PPT/quantum security games or security of a particular hash function.
-/

namespace HybridKEM

universe u v w x y z

/-- A typed, injectively encoded combiner input. -/
structure FilteredInput {I : Type u} (Key : Type v) (CT : Type w)
    (Context : Type x) (selected : I → Prop) where
  keys : I → Key
  ciphertexts : {i : I // selected i} → CT
  context : Context

/-- Restrict the ciphertext vector to exactly the selected coordinates. -/
def filteredInput {I : Type u} {Key : Type v} {CT : Type w} {Context : Type x}
    (selected : I → Prop) (keys : I → Key) (ciphertexts : I → CT)
    (context : Context) : FilteredInput Key CT Context selected :=
  ⟨keys, fun i => ciphertexts i.val, context⟩

def filteredCombine {I : Type u} {Key : Type v} {CT : Type w}
    {Context : Type x} {Out : Type y}
    (selected : I → Prop) (hash : FilteredInput Key CT Context selected → Out)
    (keys : I → Key) (ciphertexts : I → CT) (context : Context) : Out :=
  hash (filteredInput selected keys ciphertexts context)

/-- With every ciphertext coordinate selected, different ciphertext vectors
    necessarily yield different hash inputs, regardless of keys or context. -/
theorem all_selected_input_distinct
    {I : Type u} {Key : Type v} {CT : Type w} {Context : Type x}
    (selected : I → Prop) (hall : ∀ i, selected i)
    (leftKeys rightKeys : I → Key) (leftCT rightCT : I → CT)
    (leftContext rightContext : Context) (hdifferent : leftCT ≠ rightCT) :
    filteredInput selected leftKeys leftCT leftContext ≠
      filteredInput selected rightKeys rightCT rightContext := by
  intro hequal
  apply hdifferent
  funext i
  have hrestricted := congrArg
    (fun input : FilteredInput Key CT Context selected => input.ciphertexts) hequal
  exact congrFun hrestricted ⟨i, hall i⟩

/-- Exact collision extraction: no injectivity assumption on the hash is used. -/
theorem all_selected_extracts_hash_collision
    {I : Type u} {Key : Type v} {CT : Type w}
    {Context : Type x} {Out : Type y}
    (selected : I → Prop) (hall : ∀ i, selected i)
    (hash : FilteredInput Key CT Context selected → Out)
    (leftKeys rightKeys : I → Key) (leftCT rightCT : I → CT)
    (leftContext rightContext : Context)
    (hdifferent : leftCT ≠ rightCT)
    (houtput : filteredCombine selected hash leftKeys leftCT leftContext =
      filteredCombine selected hash rightKeys rightCT rightContext) :
    filteredInput selected leftKeys leftCT leftContext ≠
      filteredInput selected rightKeys rightCT rightContext ∧
    hash (filteredInput selected leftKeys leftCT leftContext) =
      hash (filteredInput selected rightKeys rightCT rightContext) := by
  exact ⟨all_selected_input_distinct selected hall leftKeys rightKeys
    leftCT rightCT leftContext rightContext hdifferent, houtput⟩

/-- Replace one component's ciphertext and preserve every other coordinate. -/
def replaceCoordinate {I : Type u} {A : Type v} [DecidableEq I]
    (values : I → A) (index : I) (replacement : A) : I → A :=
  fun i => if i = index then replacement else values i

@[simp] theorem replaceCoordinate_at
    {I : Type u} {A : Type v} [DecidableEq I]
    (values : I → A) (index : I) (replacement : A) :
    replaceCoordinate values index replacement index = replacement := by
  simp [replaceCoordinate]

theorem replaceCoordinate_elsewhere
    {I : Type u} {A : Type v} [DecidableEq I]
    (values : I → A) (index i : I) (replacement : A) (hne : i ≠ index) :
    replaceCoordinate values index replacement i = values i := by
  simp [replaceCoordinate, hne]

@[simp] theorem replaceCoordinate_current
    {I : Type u} {A : Type v} [DecidableEq I]
    (values : I → A) (index : I) :
    replaceCoordinate values index (values index) = values := by
  funext i
  by_cases heq : i = index <;> simp [replaceCoordinate, heq]

/-- An omitted coordinate cannot affect the selected projection. -/
theorem omitted_coordinate_input_identical
    {I : Type u} {Key : Type v} {CT : Type w} {Context : Type x}
    [DecidableEq I] (selected : I → Prop) (index : I) (homitted : ¬ selected index)
    (keys : I → Key) (ciphertexts : I → CT) (context : Context) (replacement : CT) :
    filteredInput selected keys (replaceCoordinate ciphertexts index replacement) context =
      filteredInput selected keys ciphertexts context := by
  have hprojection :
      (fun i : {i : I // selected i} => replaceCoordinate ciphertexts index replacement i.val) =
        (fun i : {i : I // selected i} => ciphertexts i.val) := by
    funext i
    have hne : i.val ≠ index := by
      intro heq
      apply homitted
      rw [← heq]
      exact i.property
    exact replaceCoordinate_elsewhere ciphertexts index i.val replacement hne
  exact congrArg (fun projection =>
    (FilteredInput.mk keys projection context : FilteredInput Key CT Context selected)) hprojection

/-- Every deterministic hash gives the same output when only an omitted
    ciphertext coordinate changes and all keys/context stay fixed. -/
theorem omitted_coordinate_output_identical
    {I : Type u} {Key : Type v} {CT : Type w}
    {Context : Type x} {Out : Type y}
    [DecidableEq I] (selected : I → Prop) (index : I) (homitted : ¬ selected index)
    (hash : FilteredInput Key CT Context selected → Out)
    (keys : I → Key) (ciphertexts : I → CT) (context : Context) (replacement : CT) :
    filteredCombine selected hash keys (replaceCoordinate ciphertexts index replacement) context =
      filteredCombine selected hash keys ciphertexts context := by
  exact congrArg hash
    (omitted_coordinate_input_identical selected index homitted keys ciphertexts context replacement)

/-- Distinct replacement ciphertexts give distinct full ciphertext vectors. -/
theorem different_replacements_give_different_vectors
    {I : Type u} {CT : Type v} [DecidableEq I]
    (ciphertexts : I → CT) (index : I) (left right : CT) (hdifferent : left ≠ right) :
    replaceCoordinate ciphertexts index left ≠ replaceCoordinate ciphertexts index right := by
  intro hequal
  apply hdifferent
  have h := congrFun hequal index
  simpa using h

/-- A changed omitted coordinate supplies distinct ciphertext vectors with
    identical literal hash inputs, stronger than just equal hash outputs. -/
theorem omitted_coordinate_counterexample
    {I : Type u} {Key : Type v} {CT : Type w}
    {Context : Type x} {Out : Type y}
    [DecidableEq I] (selected : I → Prop) (index : I) (homitted : ¬ selected index)
    (hash : FilteredInput Key CT Context selected → Out)
    (keys : I → Key) (ciphertexts : I → CT) (context : Context)
    (left right : CT) (hdifferent : left ≠ right) :
    replaceCoordinate ciphertexts index left ≠ replaceCoordinate ciphertexts index right ∧
    filteredInput selected keys (replaceCoordinate ciphertexts index left) context =
      filteredInput selected keys (replaceCoordinate ciphertexts index right) context ∧
    filteredCombine selected hash keys (replaceCoordinate ciphertexts index left) context =
      filteredCombine selected hash keys (replaceCoordinate ciphertexts index right) context := by
  have hleft := omitted_coordinate_input_identical
    selected index homitted keys ciphertexts context left
  have hright := omitted_coordinate_input_identical
    selected index homitted keys ciphertexts context right
  have heq := hleft.trans hright.symm
  exact ⟨different_replacements_give_different_vectors ciphertexts index left right hdifferent,
    heq, congrArg hash heq⟩

private theorem replacement_decapsulates
    {I : Type u} {Key : Type v} {CT : Type w} [DecidableEq I]
    (decaps : I → CT → Option Key) (keys : I → Key) (ciphertexts : I → CT)
    (index : I) (replacement : CT)
    (hothers : ∀ i, i ≠ index → decaps i (ciphertexts i) = some (keys i))
    (hlocal : decaps index replacement = some (keys index)) :
    ∀ i, decaps i (replaceCoordinate ciphertexts index replacement i) = some (keys i) := by
  intro i
  by_cases heq : i = index
  · subst i
    simpa using hlocal
  · simpa [replaceCoordinate, heq] using hothers i heq

/-- Exact deterministic necessity and sufficiency on a two-value ciphertext
    alphabet: the filtered input binds every ciphertext vector iff every
    coordinate is selected. This is a structural statement, not a security game. -/
theorem filtered_projection_injective_iff_all_selected
    {I : Type u} {Key : Type v} {Context : Type w}
    [DecidableEq I] (selected : I → Prop) [DecidablePred selected]
    (keys : I → Key) (context : Context) :
    (∀ i, selected i) ↔
      (∀ left right : I → Bool,
        filteredInput selected keys left context = filteredInput selected keys right context →
        left = right) := by
  constructor
  · intro hall left right hequal
    funext i
    have h := congrArg
      (fun input : FilteredInput Key Bool Context selected => input.ciphertexts) hequal
    exact congrFun h ⟨i, hall i⟩
  · intro hinjective i
    by_cases hi : selected i
    · exact hi
    · have hinput := omitted_coordinate_input_identical
        selected i hi keys (fun _ => false) context true
      have hvectors := hinjective _ _ hinput
      have h := congrFun hvectors i
      simp [replaceCoordinate] at h

/-- Any local accepted same-key collision at an omitted index lifts to an
    arbitrary-arity combined ciphertext collision with all components accepted. -/
theorem lift_omitted_local_collision
    {I : Type u} {Key : Type v} {CT : Type w}
    {Context : Type x} {Out : Type y}
    [DecidableEq I] (selected : I → Prop) (index : I) (homitted : ¬ selected index)
    (hash : FilteredInput Key CT Context selected → Out)
    (decaps : I → CT → Option Key) (keys : I → Key) (ciphertexts : I → CT)
    (context : Context) (left right : CT) (hdifferent : left ≠ right)
    (hothers : ∀ i, i ≠ index → decaps i (ciphertexts i) = some (keys i))
    (hleft : decaps index left = some (keys index))
    (hright : decaps index right = some (keys index)) :
    replaceCoordinate ciphertexts index left ≠ replaceCoordinate ciphertexts index right ∧
    (∀ i, decaps i (replaceCoordinate ciphertexts index left i) = some (keys i)) ∧
    (∀ i, decaps i (replaceCoordinate ciphertexts index right i) = some (keys i)) ∧
    filteredInput selected keys (replaceCoordinate ciphertexts index left) context =
      filteredInput selected keys (replaceCoordinate ciphertexts index right) context ∧
    filteredCombine selected hash keys (replaceCoordinate ciphertexts index left) context =
      filteredCombine selected hash keys (replaceCoordinate ciphertexts index right) context := by
  obtain ⟨hdiff, hinput, houtput⟩ := omitted_coordinate_counterexample
    selected index homitted hash keys ciphertexts context left right hdifferent
  exact ⟨hdiff,
    replacement_decapsulates decaps keys ciphertexts index left hothers hleft,
    replacement_decapsulates decaps keys ciphertexts index right hothers hright,
    hinput, houtput⟩

/-- Concrete omitted-coordinate attack from the seed-exposure wrapper. All
    unchanged components are required to have accepted ciphertexts explicitly. -/
theorem seed_exposure_lifts_through_filtered_combiner
    {I : Type u} {Seed : Type v} {BaseCT : Type w} {Key : Type x}
    {Label : Type y} {Context : Type z} {Out : Type}
    [DecidableEq I] [DecidableEq Label]
    (selected : I → Prop) (index : I) (homitted : ¬ selected index)
    (hash : FilteredInput Key (SeedCiphertext Seed BaseCT) Context selected → Out)
    (generator : Seed → Label) (baseDecap : BaseCT → Option Key)
    (fixedKey : Key) (seed : Seed)
    (decaps : I → SeedCiphertext Seed BaseCT → Option Key)
    (keys : I → Key) (ciphertexts : I → SeedCiphertext Seed BaseCT) (context : Context)
    (hcomponent : decaps index = seededDecap generator baseDecap fixedKey (generator seed))
    (hkey : keys index = fixedKey)
    (hothers : ∀ i, i ≠ index → decaps i (ciphertexts i) = some (keys i)) :
    let left := replaceCoordinate ciphertexts index (.special seed false)
    let right := replaceCoordinate ciphertexts index (.special seed true)
    left ≠ right ∧
    (∀ i, decaps i (left i) = some (keys i)) ∧
    (∀ i, decaps i (right i) = some (keys i)) ∧
    filteredInput selected keys left context = filteredInput selected keys right context ∧
    filteredCombine selected hash keys left context =
      filteredCombine selected hash keys right context := by
  obtain ⟨hdifferent, hleft, hright⟩ :=
    exposed_seed_collision generator baseDecap fixedKey seed
  apply lift_omitted_local_collision selected index homitted hash decaps keys ciphertexts
    context (.special seed false) (.special seed true) hdifferent hothers
  · simpa [hcomponent, hkey] using hleft
  · simpa [hcomponent, hkey] using hright

/-- Wrap every component and use its own exposed generating seed. All initial
    ciphertexts are accepted specials, so there is no correctness or acceptance
    premise about any base KEM. The seed vector may be instantiated by independent
    component seeds; the deterministic conclusion does not require independence. -/
theorem all_wrappers_omitted_coordinate_collision
    {I : Type u} {Seed : Type v} {BaseCT : Type w} {Key : Type x}
    {Label : Type y} {Context : Type z} {Out : Type}
    [DecidableEq I] [DecidableEq Label]
    (selected : I → Prop) (index : I) (homitted : ¬ selected index)
    (hash : FilteredInput Key (SeedCiphertext Seed BaseCT) Context selected → Out)
    (generator : I → Seed → Label) (baseDecap : I → BaseCT → Option Key)
    (fixedKey : Key) (seeds : I → Seed) (context : Context) :
    let decaps := fun i => seededDecap (generator i) (baseDecap i) fixedKey (generator i (seeds i))
    let keys := fun _ : I => fixedKey
    let left := fun i : I => (SeedCiphertext.special (seeds i) false : SeedCiphertext Seed BaseCT)
    let right := replaceCoordinate left index (.special (seeds index) true)
    left ≠ right ∧
    (∀ i, decaps i (left i) = some (keys i)) ∧
    (∀ i, decaps i (right i) = some (keys i)) ∧
    filteredInput selected keys left context = filteredInput selected keys right context ∧
    filteredCombine selected hash keys left context =
      filteredCombine selected hash keys right context := by
  have h := seed_exposure_lifts_through_filtered_combiner
    selected index homitted hash (generator index) (baseDecap index) fixedKey (seeds index)
    (fun i => seededDecap (generator i) (baseDecap i) fixedKey (generator i (seeds i)))
    (fun _ : I => fixedKey)
    (fun i : I => (SeedCiphertext.special (seeds i) false : SeedCiphertext Seed BaseCT))
    context rfl rfl (by
      intro i hi
      simp [seededDecap])
  simpa only [replaceCoordinate_current] using h

#print axioms all_selected_extracts_hash_collision
#print axioms omitted_coordinate_counterexample
#print axioms filtered_projection_injective_iff_all_selected
#print axioms lift_omitted_local_collision
#print axioms seed_exposure_lifts_through_filtered_combiner
#print axioms all_wrappers_omitted_coordinate_collision

end HybridKEM
