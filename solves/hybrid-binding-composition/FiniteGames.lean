import FilteredCombiner

/-
  Finite same-key ciphertext-binding experiments and exact reduction counts.

  A hidden state determines decapsulation. The adversary receives only a
  separately supplied view of that state plus its random coins. A finite
  outcome list and arbitrary natural multiplicities specify the joint state/
  coin distribution. All bounds are exact unnormalized probability bounds;
  division by positive total mass gives the corresponding rational bounds.

  This is an explicit finite-game model, not a model of PPT adversaries,
  adaptive IND-CCA, quantum computation, asymptotic security, or a particular
  paper's complete game suite. In particular, choosing the exposed view is
  part of the experiment specification, not an implicit leakage assumption.
-/

namespace HybridKEM

/-- A same-key binding win: different ciphertexts, equal outputs, no rejection. -/
abbrev BindingWinProp {CT Key : Type}
    (decap : CT → Option Key) (pair : CT × CT) : Prop :=
  pair.1 ≠ pair.2 ∧ decap pair.1 = decap pair.2 ∧ decap pair.1 ≠ none

def bindingWin {CT Key : Type} [DecidableEq CT] [DecidableEq Key]
    (decap : CT → Option Key) (pair : CT × CT) : Bool :=
  decide (BindingWinProp decap pair)

@[simp] theorem bindingWin_true_iff {CT Key : Type} [DecidableEq CT] [DecidableEq Key]
    (decap : CT → Option Key) (pair : CT × CT) :
    bindingWin decap pair = true ↔ BindingWinProp decap pair := by
  simp [bindingWin]

/-- The state may contain keys/seeds; only `view state` is given to the adversary. -/
def bindingExperiment {State View Coins CT Key : Type}
    [DecidableEq CT] [DecidableEq Key]
    (view : State → View) (decap : State → CT → Option Key)
    (adversary : View → Coins → CT × CT) (outcome : State × Coins) : Bool :=
  bindingWin (decap outcome.1) (adversary (view outcome.1) outcome.2)

abbrev CollisionWinProp {Input Out : Type}
    (hash : Input → Out) (pair : Input × Input) : Prop :=
  pair.1 ≠ pair.2 ∧ hash pair.1 = hash pair.2

def collisionWin {Input Out : Type} [DecidableEq Input] [DecidableEq Out]
    (hash : Input → Out) (pair : Input × Input) : Bool :=
  decide (CollisionWinProp hash pair)

@[simp] theorem collisionWin_true_iff {Input Out : Type}
    [DecidableEq Input] [DecidableEq Out]
    (hash : Input → Out) (pair : Input × Input) :
    collisionWin hash pair = true ↔ CollisionWinProp hash pair := by
  simp [collisionWin]

theorem indicator_le_of_imp (left right : Bool)
    (h : left = true → right = true) : indicator left ≤ indicator right := by
  cases left <;> cases right <;> simp_all [indicator]

theorem indicator_le_add_of_imp (bad left right : Bool)
    (h : bad = true → left = true ∨ right = true) :
    indicator bad ≤ indicator left + indicator right := by
  cases bad <;> cases left <;> cases right <;> simp_all [indicator]

theorem mass_le_of_event_imp {Ω : Type}
    (samples : List Ω) (multiplicity : Ω → Nat) (left right : Ω → Bool)
    (h : ∀ ω ∈ samples, left ω = true → right ω = true) :
    mass samples multiplicity left ≤ mass samples multiplicity right := by
  unfold mass
  apply total_mono
  intro ω hω
  exact Nat.mul_le_mul_left (multiplicity ω)
    (indicator_le_of_imp (left ω) (right ω) (h ω hω))

/-- Generic hash-postprocessed successful decapsulation. -/
def hashedDecap {CT Prekey Input Out : Type}
    (decode : CT → Option Prekey) (encode : Prekey → CT → Input)
    (hash : Input → Out) (ciphertext : CT) : Option Out :=
  (decode ciphertext).map (fun key => hash (encode key ciphertext))

/-- Reduction output: actual two hash inputs on successful decoding, and an
    equal fallback pair otherwise (which can never win collision finding). -/
def hashInputPair {CT Prekey Input : Type}
    (decode : CT → Option Prekey) (encode : Prekey → CT → Input)
    (fallback : Input) (pair : CT × CT) : Input × Input :=
  match decode pair.1, decode pair.2 with
  | some left, some right => (encode left pair.1, encode right pair.2)
  | _, _ => (fallback, fallback)

/-- A winning binding output yields a literal collision of the hash. -/
theorem hashed_binding_win_extracts_collision
    {CT Prekey Input Out : Type}
    (decode : CT → Option Prekey) (encode : Prekey → CT → Input)
    (hash : Input → Out) (fallback : Input) (pair : CT × CT)
    (hencode : ∀ left right c c', c ≠ c' → encode left c ≠ encode right c')
    (hwin : BindingWinProp (hashedDecap decode encode hash) pair) :
    CollisionWinProp hash (hashInputPair decode encode fallback pair) := by
  obtain ⟨c, c'⟩ := pair
  cases hl : decode c with
  | none =>
      have hnonreject := hwin.2.2
      simp [hashedDecap, hl] at hnonreject
  | some left =>
      cases hr : decode c' with
      | none =>
          have heq := hwin.2.1
          simp [hashedDecap, hl, hr] at heq
      | some right =>
          have hneq := hencode left right c c' hwin.1
          have heq : hash (encode left c) = hash (encode right c') := by
            simpa [hashedDecap, hl, hr] using hwin.2.1
          simpa [CollisionWinProp, hashInputPair, hl, hr] using And.intro hneq heq

/-- Exact finite-game reduction bound with coefficient one. Neither the joint
    state/coin distribution nor the component decapsulation must be independent. -/
theorem finite_hash_binding_reduction
    {State View Coins CT Prekey Input Out : Type}
    [DecidableEq CT] [DecidableEq Input] [DecidableEq Out]
    (samples : List (State × Coins)) (multiplicity : State × Coins → Nat)
    (view : State → View) (decode : State → CT → Option Prekey)
    (encode : State → Prekey → CT → Input) (hash : Input → Out) (fallback : Input)
    (adversary : View → Coins → CT × CT)
    (hencode : ∀ s left right c c', c ≠ c' → encode s left c ≠ encode s right c') :
    mass samples multiplicity
      (bindingExperiment view (fun s => hashedDecap (decode s) (encode s) hash) adversary) ≤
    mass samples multiplicity (fun outcome => collisionWin hash
      (hashInputPair (decode outcome.1) (encode outcome.1) fallback
        (adversary (view outcome.1) outcome.2))) := by
  apply mass_le_of_event_imp
  intro outcome ho hwin
  apply (collisionWin_true_iff _ _).2
  apply hashed_binding_win_extracts_collision (decode outcome.1) (encode outcome.1)
    hash fallback (adversary (view outcome.1) outcome.2) (hencode outcome.1)
  exact (bindingWin_true_iff _ _).1 hwin

/-- The arbitrary-arity full-ciphertext combiner instantiates the exact finite
    binding-to-hash-collision reduction, with no component binding assumptions. -/
theorem full_ciphertext_finite_game_bound
    {I Key CT Context Out State View Coins : Type}
    [DecidableEq (I → CT)] [DecidableEq Out]
    (selected : I → Prop) [DecidableEq (FilteredInput Key CT Context selected)]
    (hall : ∀ i, selected i)
    (hash : FilteredInput Key CT Context selected → Out)
    (decode : State → (I → CT) → Option (I → Key)) (context : State → Context)
    (fallbackInput : FilteredInput Key CT Context selected)
    (view : State → View) (adversary : View → Coins → (I → CT) × (I → CT))
    (samples : List (State × Coins)) (multiplicity : State × Coins → Nat) :
    mass samples multiplicity
      (bindingExperiment view
        (fun s => hashedDecap (decode s)
          (fun keys cts => filteredInput selected keys cts (context s)) hash) adversary) ≤
    mass samples multiplicity (fun outcome => collisionWin hash
      (hashInputPair (decode outcome.1)
        (fun keys cts => filteredInput selected keys cts (context outcome.1))
        fallbackInput (adversary (view outcome.1) outcome.2))) := by
  apply finite_hash_binding_reduction samples multiplicity view decode
    (fun s keys cts => filteredInput selected keys cts (context s))
    hash fallbackInput adversary
  intro s left right c c' hneq
  exact all_selected_input_distinct selected hall left right c c'
    (context s) (context s) hneq

/-- The exposed-seed adversary needs the seed and no secret base decapsulation. -/
def exposedSeedAdversary {Seed BaseCT Coins : Type}
    (seed : Seed) (_coins : Coins) : SeedCiphertext Seed BaseCT × SeedCiphertext Seed BaseCT :=
  (.special seed false, .special seed true)

theorem exposed_seed_experiment_always_wins
    {Seed BaseCT Key Label Coins : Type}
    [DecidableEq Seed] [DecidableEq BaseCT] [DecidableEq Key] [DecidableEq Label]
    (generator : Seed → Label) (baseDecap : Seed → BaseCT → Option Key)
    (fixedKey : Key) (outcome : Seed × Coins) :
    bindingExperiment (fun s : Seed => s)
      (fun s => seededDecap generator (baseDecap s) fixedKey (generator s))
      exposedSeedAdversary outcome = true := by
  simp [bindingExperiment, bindingWin, BindingWinProp, exposedSeedAdversary, seededDecap]

/-- Success numerator equals total sample mass for every finite seed/coin
    distribution. With positive total mass, this is exact success probability one. -/
theorem exposed_seed_finite_game_exact_count
    {Seed BaseCT Key Label Coins : Type}
    [DecidableEq Seed] [DecidableEq BaseCT] [DecidableEq Key] [DecidableEq Label]
    (generator : Seed → Label) (baseDecap : Seed → BaseCT → Option Key)
    (fixedKey : Key) (samples : List (Seed × Coins)) (multiplicity : Seed × Coins → Nat) :
    mass samples multiplicity
      (bindingExperiment (fun s : Seed => s)
        (fun s => seededDecap generator (baseDecap s) fixedKey (generator s))
        exposedSeedAdversary) = total samples multiplicity := by
  unfold mass
  apply total_ext
  intro outcome ho
  rw [exposed_seed_experiment_always_wins]
  simp

/-- Extract two ordinary ciphertexts; any special ciphertext makes the output
    an equal fallback pair, which cannot be a binding win. -/
def extractNormalPair {Seed CT : Type} (fallback : CT)
    (pair : SeedCiphertext Seed CT × SeedCiphertext Seed CT) : CT × CT :=
  match pair.1, pair.2 with
  | .normal left, .normal right => (left, right)
  | _, _ => (fallback, fallback)

def seedImageEvent {Seed Label : Type} [DecidableEq Label]
    (seedPool : List Seed) (generator : Seed → Label) (label : Label) : Bool :=
  seedPool.any (fun seed => decide (generator seed = label))

/-- A complete finite seed pool makes the image event exact. -/
theorem no_seed_image_implies_outside_range
    {Seed Label : Type} [DecidableEq Label]
    (seedPool : List Seed) (hcomplete : ∀ seed, seed ∈ seedPool)
    (generator : Seed → Label) (label : Label)
    (himage : seedImageEvent seedPool generator label = false) :
    ∀ seed, generator seed ≠ label := by
  intro seed heq
  have h := List.any_eq_false.mp himage seed (hcomplete seed)
  simp [heq] at h

/-- The exact semantic reduction: outside the bad-label event, every wrapper
    binding win is a base binding win produced by the normal-pair extractor. -/
theorem wrapper_win_implies_base_or_image
    {Seed CT Key Label : Type} [DecidableEq Label]
    (seedPool : List Seed) (hcomplete : ∀ seed, seed ∈ seedPool)
    (generator : Seed → Label) (label : Label)
    (baseDecap : CT → Option Key) (fixedKey : Key) (fallback : CT)
    (pair : SeedCiphertext Seed CT × SeedCiphertext Seed CT)
    (hwin : BindingWinProp (seededDecap generator baseDecap fixedKey label) pair) :
    BindingWinProp baseDecap (extractNormalPair fallback pair) ∨
      seedImageEvent seedPool generator label = true := by
  cases himage : seedImageEvent seedPool generator label with
  | true => exact Or.inr rfl
  | false =>
      left
      have houtside := no_seed_image_implies_outside_range
        seedPool hcomplete generator label himage
      obtain ⟨left, right⟩ := pair
      cases left with
      | normal c =>
          cases right with
          | normal c' =>
              simpa [BindingWinProp, seededDecap, extractNormalPair] using hwin
          | special seed flag =>
              have heq := hwin.2.1
              have hnonreject := hwin.2.2
              simp only [seededDecap, if_neg (houtside seed)] at heq hnonreject
              exact False.elim (hnonreject heq)
      | special seed flag =>
          have hnonreject := hwin.2.2
          simp [seededDecap, houtside seed] at hnonreject

/-- Explicit finite-game union bound, derived through the weighted event-cover
    theorem. The base adversary extracts normal pairs and otherwise outputs an
    equal fallback pair; no change to the exposed view is made. -/
theorem wrapper_binding_finite_game_bound
    {State View Coins Seed CT Key Label : Type}
    [DecidableEq Seed] [DecidableEq CT] [DecidableEq Key] [DecidableEq Label]
    (seedPool : List Seed) (hcomplete : ∀ seed, seed ∈ seedPool)
    (generator : Seed → Label) (label : State → Label)
    (baseDecap : State → CT → Option Key) (fixedKey : Key) (fallback : CT)
    (view : State → View)
    (adversary : View → Coins → SeedCiphertext Seed CT × SeedCiphertext Seed CT)
    (samples : List (State × Coins)) (multiplicity : State × Coins → Nat) :
    mass samples multiplicity
      (bindingExperiment view
        (fun s => seededDecap generator (baseDecap s) fixedKey (label s)) adversary) ≤
    mass samples multiplicity
      (bindingExperiment view baseDecap
        (fun v r => extractNormalPair fallback (adversary v r))) +
    mass samples multiplicity (fun outcome => seedImageEvent seedPool generator (label outcome.1)) := by
  let bad := bindingExperiment view
    (fun s => seededDecap generator (baseDecap s) fixedKey (label s)) adversary
  let baseWin := bindingExperiment view baseDecap
    (fun v r => extractNormalPair fallback (adversary v r))
  let imageWin := fun outcome : State × Coins => seedImageEvent seedPool generator (label outcome.1)
  have hpoint : ∀ outcome,
      indicator (bad outcome) ≤ indicator (baseWin outcome) + indicator (imageWin outcome) := by
    intro outcome
    apply indicator_le_add_of_imp
    intro hwin
    have hw : BindingWinProp
        (seededDecap generator (baseDecap outcome.1) fixedKey (label outcome.1))
        (adversary (view outcome.1) outcome.2) := (bindingWin_true_iff _ _).1 hwin
    have h := wrapper_win_implies_base_or_image seedPool hcomplete generator (label outcome.1)
      (baseDecap outcome.1) fixedKey fallback (adversary (view outcome.1) outcome.2) hw
    cases h with
    | inl hb => exact Or.inl ((bindingWin_true_iff _ _).2 hb)
    | inr hi => exact Or.inr hi
  have hcover := threshold_event_cover samples [false, true] multiplicity bad
    (fun flag outcome => if flag then imageWin outcome else baseWin outcome) 1 (by
      intro outcome ho
      simpa [total] using hpoint outcome)
  simpa [total, bad, baseWin, imageWin] using hcover

#print axioms finite_hash_binding_reduction
#print axioms full_ciphertext_finite_game_bound
#print axioms exposed_seed_finite_game_exact_count
#print axioms wrapper_binding_finite_game_bound

end HybridKEM
