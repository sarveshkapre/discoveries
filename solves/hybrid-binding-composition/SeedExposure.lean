import AcceptanceProduct

/-
  Deterministic seed-exposure separator and a finite image-size counting bound.

  Exposing a generating seed is stronger than exposing only its image label.
  This file proves the wrapper semantics and the finite counting statement.
  It makes no PRG, one-wayness, IND-CCA, WKR, seeded-LEAK, or asymptotic
  cryptographic-game claim: those require separately specified experiments
  and reductions.
-/

namespace HybridKEM

universe u v w x y

inductive SeedCiphertext (Seed : Type u) (CT : Type v) where
  | normal : CT → SeedCiphertext Seed CT
  | special : Seed → Bool → SeedCiphertext Seed CT
  deriving DecidableEq

/-- The Boolean flag is deliberately ignored after successful seed validation. -/
def seededDecap {Seed : Type u} {CT : Type v} {Key : Type w} {Label : Type x}
    [DecidableEq Label] (generator : Seed → Label)
    (baseDecap : CT → Option Key) (fixedKey : Key) (label : Label) :
    SeedCiphertext Seed CT → Option Key
  | .normal c => baseDecap c
  | .special seed _ => if generator seed = label then some fixedKey else none

/-- Knowing a generating seed exposes two distinct accepted ciphertexts
    decapsulating to the same shared key. -/
theorem exposed_seed_collision
    {Seed : Type u} {CT : Type v} {Key : Type w} {Label : Type x}
    [DecidableEq Label] (generator : Seed → Label)
    (baseDecap : CT → Option Key) (fixedKey : Key) (seed : Seed) :
    (SeedCiphertext.special seed false : SeedCiphertext Seed CT) ≠ .special seed true ∧
    seededDecap generator baseDecap fixedKey (generator seed) (.special seed false) = some fixedKey ∧
    seededDecap generator baseDecap fixedKey (generator seed) (.special seed true) = some fixedKey := by
  simp [seededDecap]

/-- Labels outside the generator's range accept no special ciphertext. -/
theorem outside_range_rejects_special
    {Seed : Type u} {CT : Type v} {Key : Type w} {Label : Type x}
    [DecidableEq Label] (generator : Seed → Label)
    (baseDecap : CT → Option Key) (fixedKey : Key) (label : Label)
    (houtside : ∀ seed, generator seed ≠ label) (seed : Seed) (flag : Bool) :
    seededDecap generator baseDecap fixedKey label (.special seed flag) = none := by
  simp [seededDecap, houtside seed]

/-- Successful ciphertexts at an outside-range label must be ordinary base ones. -/
theorem outside_range_success_is_normal
    {Seed : Type u} {CT : Type v} {Key : Type w} {Label : Type x}
    [DecidableEq Label] (generator : Seed → Label)
    (baseDecap : CT → Option Key) (fixedKey : Key) (label : Label)
    (houtside : ∀ seed, generator seed ≠ label)
    (ciphertext : SeedCiphertext Seed CT) (key : Key)
    (haccept : seededDecap generator baseDecap fixedKey label ciphertext = some key) :
    ∃ c : CT, ciphertext = .normal c ∧ baseDecap c = some key := by
  cases ciphertext with
  | normal c => exact ⟨c, rfl, haccept⟩
  | special seed flag =>
      rw [outside_range_rejects_special generator baseDecap fixedKey label houtside seed flag] at haccept
      contradiction

/-- Any successful same-key collision outside the label range extracts a
    same-key collision of the base decapsulation function. -/
theorem outside_range_collision_extracts_base
    {Seed : Type u} {CT : Type v} {Key : Type w} {Label : Type x}
    [DecidableEq Label] (generator : Seed → Label)
    (baseDecap : CT → Option Key) (fixedKey : Key) (label : Label)
    (houtside : ∀ seed, generator seed ≠ label)
    (left right : SeedCiphertext Seed CT) (key : Key)
    (hdistinct : left ≠ right)
    (hleft : seededDecap generator baseDecap fixedKey label left = some key)
    (hright : seededDecap generator baseDecap fixedKey label right = some key) :
    ∃ c c' : CT, c ≠ c' ∧ baseDecap c = some key ∧ baseDecap c' = some key := by
  obtain ⟨c, hc, hdc⟩ := outside_range_success_is_normal
    generator baseDecap fixedKey label houtside left key hleft
  obtain ⟨c', hc', hdc'⟩ := outside_range_success_is_normal
    generator baseDecap fixedKey label houtside right key hright
  refine ⟨c, c', ?_, hdc, hdc'⟩
  intro heq
  apply hdistinct
  rw [hc, hc', heq]

/-- A postprocessor receiving only the shared key and unchanged other fields. -/
def combineOmittingCiphertext {CT : Type u} {Key : Type v}
    {Other : Type w} {Combined : Type x}
    (decap : CT → Option Key) (combine : Key → Other → Combined)
    (other : Other) (ciphertext : CT) : Option Combined :=
  (decap ciphertext).map (fun key => combine key other)

/-- Omitting this ciphertext leaves the two exposed-seed combiner inputs,
    and hence every deterministic postprocessed output, exactly equal. -/
theorem exposed_seed_survives_omitting_combiner
    {Seed : Type u} {CT : Type v} {Key : Type w} {Label : Type x}
    {Other : Type y} {Combined : Type}
    [DecidableEq Label] (generator : Seed → Label)
    (baseDecap : CT → Option Key) (fixedKey : Key) (seed : Seed)
    (combine : Key → Other → Combined) (other : Other) :
    combineOmittingCiphertext
      (seededDecap generator baseDecap fixedKey (generator seed)) combine other
      (.special seed false) = some (combine fixedKey other) ∧
    combineOmittingCiphertext
      (seededDecap generator baseDecap fixedKey (generator seed)) combine other
      (.special seed true) = some (combine fixedKey other) := by
  simp [combineOmittingCiphertext, seededDecap]

private theorem total_zero {Ω : Type u} (samples : List Ω) :
    total samples (fun _ => 0) = 0 := by
  induction samples with
  | nil => rfl
  | cons x rest ih => simp [total, ih]

private theorem eq_count_zero_of_not_mem
    {Label : Type u} [DecidableEq Label]
    (labels : List Label) (label : Label) (hnot : label ∉ labels) :
    total labels (fun x => indicator (decide (x = label))) = 0 := by
  calc
    _ = total labels (fun _ => 0) := by
      apply total_ext
      intro x hx
      have hne : x ≠ label := by
        intro h
        apply hnot
        rw [← h]
        exact hx
      simp [hne, indicator]
    _ = 0 := total_zero _

/-- A duplicate-free sample pool contains a fixed label at most once. -/
theorem singleton_label_count_le_one
    {Label : Type u} [DecidableEq Label]
    (labels : List Label) (label : Label) (hnodup : labels.Nodup) :
    total labels (fun x => indicator (decide (x = label))) ≤ 1 := by
  induction labels with
  | nil => simp [total]
  | cons x rest ih =>
      obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnodup
      by_cases heq : x = label
      · subst label
        rw [total_cons, eq_count_zero_of_not_mem rest x hnot]
        simp [indicator]
      · simpa [total, indicator, heq] using ih hrest

/-- Indicator of a union is bounded by the sum of its indicators. -/
theorem any_indicator_bound {Ω : Type u} (samples : List Ω) (event : Ω → Bool) :
    indicator (samples.any event) ≤ total samples (fun x => indicator (event x)) := by
  induction samples with
  | nil => simp [total, indicator]
  | cons x rest ih =>
      cases hx : event x
      · simpa only [List.any_cons, hx, Bool.false_or, total_cons,
          indicator_false, Nat.zero_add] using ih
      · simp only [List.any_cons, hx, Bool.true_or, total_cons, indicator_true]
        omega

/-- The finite label image has size at most the number of seed samples.
    No injectivity of the generator, and no unique seed list, is required. -/
theorem finite_seed_image_count_bound
    {Seed : Type u} {Label : Type v} [DecidableEq Label]
    (generator : Seed → Label) (seeds : List Seed) (labels : List Label)
    (hnodup : labels.Nodup) :
    total labels (fun label => indicator
      (seeds.any (fun seed => decide (generator seed = label)))) ≤ seeds.length := by
  calc
    _ ≤ total labels (fun label => total seeds
        (fun seed => indicator (decide (generator seed = label)))) := by
      apply total_mono
      intro label hl
      exact any_indicator_bound seeds _
    _ = total seeds (fun seed => total labels
        (fun label => indicator (decide (generator seed = label)))) := total_comm _ _ _
    _ ≤ total seeds (fun _ => 1) := by
      apply total_mono
      intro seed hs
      have h := singleton_label_count_le_one labels (generator seed) hnodup
      simpa [eq_comm] using h
    _ = seeds.length := total_one_eq_length _

#print axioms exposed_seed_collision
#print axioms outside_range_collision_extracts_base
#print axioms exposed_seed_survives_omitting_combiner
#print axioms finite_seed_image_count_bound

end HybridKEM
