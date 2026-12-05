import CircleConditionalCopies
import CircleEntropyProfile

namespace CircleFiniteProbability

open scoped BigOperators

private abbrev Slot := Fin 3

universe u
variable {Ω : Type*} {ι : Type u} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
  [DecidableEq ι] {V : ι → Type u} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Old coordinates retain their labels, while the conditional copy positions
are indexed independently of them. -/
def oldLabels (s : Finset ι) : Finset (ι ⊕ Slot) :=
  s.map ⟨Sum.inl, Sum.inl_injective⟩

@[simp] theorem mem_oldLabels_left (s : Finset ι) (i : ι) :
    Sum.inl i ∈ oldLabels s ↔ i ∈ s := by simp [oldLabels]

@[simp] theorem mem_oldLabels_right (s : Finset ι) (i : Slot) :
    Sum.inr i ∉ oldLabels s := by simp [oldLabels]

@[simp] theorem oldLabels_empty : oldLabels (∅ : Finset ι) = ∅ := rfl

@[simp] theorem oldLabels_union (s t : Finset ι) :
    oldLabels (s ∪ t) = oldLabels s ∪ oldLabels t := by simp [oldLabels, Finset.map_union]

private def viewOn (V : ι → Type u) (b : Finset ι) (i : ι ⊕ Slot) : Type u :=
  match i with
  | .inl j => V j
  | .inr _ => (j : b) → V j

private instance sampledFintype (b : Finset ι) (i : ι ⊕ Slot) : Fintype (viewOn V b i) := by
  cases i <;> (change Fintype _; delta viewOn; infer_instance)

private instance sampledDecidableEq (b : Finset ι) (i : ι ⊕ Slot) : DecidableEq (viewOn V b i) := by
  cases i <;> (change DecidableEq _; delta viewOn; infer_instance)

private def extendLabels (x : ∀ i, Ω → V i) (b : Finset ι) (i : ι ⊕ Slot)
    (w : Ω × (Slot → (j : b) → V j)) : viewOn V b i :=
  match i with
  | .inl j => x j w.1
  | .inr j => w.2 j

noncomputable def copiedProfile (p : Law Ω) (x : ∀ i, Ω → V i) (ctx b : Finset ι) :
    Finset (ι ⊕ Slot) → ℝ :=
  profile (p.conditionalCopies (observe x ctx) (observe x b) Slot) (extendLabels x b)

theorem copiedProfile_shannon (p : Law Ω) (x : ∀ i, Ω → V i) (ctx b : Finset ι) :
    CircleInformation.IsShannon (copiedProfile p x ctx b) := by
  let w := Classical.choice ‹Nonempty Ω›
  letI : Nonempty (Ω × (Slot → (i : b) → V i)) := ⟨(w,fun _ => observe x b w)⟩
  exact profile_shannon _ _

@[simp] theorem copiedProfile_old (p : Law Ω) (x : ∀ i, Ω → V i) (ctx b s : Finset ι) :
    copiedProfile p x ctx b (oldLabels s) = profile p x s := by
  let q := p.conditionalCopies (observe x ctx) (observe x b) Slot
  change q.entropy (observe (extendLabels x b) (oldLabels s)) = profile p x s
  calc
    _ = q.entropy (fun w => observe x s w.1) := by
      apply q.entropy_eq_of_fibers
      intro v w
      letI : Nonempty (Ω × (Slot → (i : b) → V i)) := ⟨v⟩
      rw [observe_eq_iff, observe_eq_iff]
      constructor
      · intro h i hi
        exact h (.inl i) ((mem_oldLabels_left _ _).mpr hi)
      · intro h i hi
        cases i with
        | inl i => exact h i ((mem_oldLabels_left _ _).mp hi)
        | inr i => exact False.elim ((mem_oldLabels_right _ _) hi)
    _ = _ := p.extend_entropy_old _ _

/-- Sample zero is the original target tuple. Each other sample is a single
new coordinate whose value is itself a target tuple. -/
def sampleLabels (b : Finset ι) (slots : Finset (Option Slot)) : Finset (ι ⊕ Slot) :=
  slots.biUnion fun slot => match slot with
    | none => oldLabels b
    | some i => {Sum.inr i}

@[simp] theorem mem_sampleLabels_left (b : Finset ι) (slots : Finset (Option Slot)) (i : ι) :
    Sum.inl i ∈ sampleLabels b slots ↔ none ∈ slots ∧ i ∈ b := by
  unfold sampleLabels
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j,hj,hi⟩
    cases j with
    | none => exact ⟨hj, (mem_oldLabels_left _ _).mp hi⟩
    | some j => simp at hi
  · rintro ⟨hj,hi⟩
    exact ⟨none, hj, (mem_oldLabels_left _ _).mpr hi⟩

@[simp] theorem mem_sampleLabels_right (b : Finset ι) (slots : Finset (Option Slot)) (i : Slot) :
    Sum.inr i ∈ sampleLabels b slots ↔ some i ∈ slots := by
  unfold sampleLabels
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j,hj,hi⟩
    cases j with
    | none => exact False.elim ((mem_oldLabels_right _ _) hi)
    | some j =>
      have hij : i = j := by simpa using hi
      rwa [hij]
  · intro hi
    exact ⟨some i, hi, Finset.mem_singleton_self _⟩

private theorem selectedFibers {J : Type*} (x : ∀ i, Ω → V i) (b s : Finset ι)
    (slots : Finset (Option Slot)) (select : J → Option Slot)
    (cover : ∀ r, r ∈ slots ↔ ∃ j, select j = r) (v w : Ω × (Slot → (i : b) → V i)) :
    observe (extendLabels x b) (oldLabels s ∪ sampleLabels b slots) v =
      observe (extendLabels x b) (oldLabels s ∪ sampleLabels b slots) w ↔
      (observe x s v.1, fun j => Law.adjoinSample (observe x b v.1) v.2 (select j)) =
      (observe x s w.1, fun j => Law.adjoinSample (observe x b w.1) w.2 (select j)) := by
  letI : Nonempty (Ω × (Slot → (i : b) → V i)) := ⟨v⟩
  rw [observe_eq_iff, Prod.mk.injEq, observe_eq_iff]
  constructor
  · intro h
    refine ⟨fun i hi => h (.inl i) (Finset.mem_union_left _ ((mem_oldLabels_left _ _).mpr hi)), ?_⟩
    funext j
    have member := (cover (select j)).mpr ⟨j,rfl⟩
    cases hj : select j with
    | none =>
      rw [hj] at member
      simp only [Law.adjoinSample]
      rw [observe_eq_iff]
      exact fun i hi => h (.inl i) (Finset.mem_union_right _ ((mem_sampleLabels_left _ _ _).mpr ⟨member,hi⟩))
    | some i =>
      rw [hj] at member
      exact h (.inr i) (Finset.mem_union_right _ ((mem_sampleLabels_right _ _ _).mpr member))
  · rintro ⟨hs,hr⟩ i hi
    cases i with
    | inl i =>
      simp only [Finset.mem_union, mem_oldLabels_left, mem_sampleLabels_left] at hi
      rcases hi with hi | ⟨hn,hi⟩
      · exact hs i hi
      · obtain ⟨j,hj⟩ := (cover none).mp hn
        have h := congrFun hr j
        rw [hj] at h
        exact (observe_eq_iff x b v.1 w.1).mp h i hi
    | inr i =>
      simp only [Finset.mem_union, mem_oldLabels_right, false_or, mem_sampleLabels_right] at hi
      obtain ⟨j,hj⟩ := (cover (some i)).mp hi
      have h := congrFun hr j
      rwa [hj] at h

private def restrictView {s t : Finset ι} (hst : s ⊆ t) (w : (i : t) → V i) : (i : s) → V i :=
  fun i => w ⟨i,hst i.property⟩

/-- Equal-size selections from the four target samples have the same joint
entropy with any restriction of the old sampling context. -/
theorem selected_entropy_eq (p : Law Ω) (x : ∀ i, Ω → V i)
    (ctx b s : Finset ι) (hs : s ⊆ ctx) (left right : Finset (Option Slot))
    (hcard : left.card = right.card) :
    copiedProfile p x ctx b (oldLabels s ∪ sampleLabels b left) =
    copiedProfile p x ctx b (oldLabels s ∪ sampleLabels b right) := by
  classical
  let bij : ↥left ≃ ↥right := Fintype.equivOfCardEq (by simpa using hcard)
  let selL : ↥left ↪ Option Slot := ⟨Subtype.val, Subtype.val_injective⟩
  let selR : ↥left ↪ Option Slot := bij.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have covL (i : Option Slot) : i ∈ left ↔ ∃ j, selL j = i :=
    ⟨fun h => ⟨⟨i,h⟩,rfl⟩, by rintro ⟨⟨j,hj⟩,rfl⟩; exact hj⟩
  have covR (i : Option Slot) : i ∈ right ↔ ∃ j, selR j = i := by
    constructor
    · intro h
      refine ⟨bij.symm ⟨i,h⟩, ?_⟩
      change (bij (bij.symm ⟨i,h⟩)).val = i
      rw [bij.apply_symm_apply]
    · rintro ⟨j,rfl⟩
      exact (bij j).property
  let q := p.conditionalCopies (observe x ctx) (observe x b) Slot
  let obs (sel : ↥left ↪ Option Slot) (w : Ω × (Slot → (i : b) → V i)) :=
    (observe x ctx w.1, fun j => Law.adjoinSample (observe x b w.1) w.2 (sel j))
  let shrink (w : ((i : ctx) → V i) × ((j : left) → (i : b) → V i)) :=
    (restrictView hs w.1,w.2)
  have hL := p.copy_all_restricted (observe x ctx) (observe x b) selL
  have hR := p.copy_all_restricted (observe x ctx) (observe x b) selR
  have hlaw : q.map (obs selL) = q.map (obs selR) := hL.trans hR.symm
  have hent := congrArg (fun law => law.entropy shrink) hlaw
  rw [Law.entropy_map, Law.entropy_map] at hent
  change q.entropy (observe (extendLabels x b) (oldLabels s ∪ sampleLabels b left)) =
    q.entropy (observe (extendLabels x b) (oldLabels s ∪ sampleLabels b right))
  exact (q.entropy_eq_of_fibers _ _ (selectedFibers x b s left selL covL)).trans
    (hent.trans (q.entropy_eq_of_fibers _ _ (selectedFibers x b s right selR covR)).symm)

@[simp] theorem sampleLabels_none (b : Finset ι) : sampleLabels b {none} = oldLabels b := by
  simp [sampleLabels, Finset.singleton_biUnion]

@[simp] theorem sampleLabels_some (b : Finset ι) (i : Slot) :
    sampleLabels b {some i} = {Sum.inr i} := by simp [sampleLabels, Finset.singleton_biUnion]

theorem sampleLabels_union (b : Finset ι) (a c : Finset (Option Slot)) :
    sampleLabels b (a ∪ c) = sampleLabels b a ∪ sampleLabels b c := by
  ext i
  cases i <;> simp only [mem_sampleLabels_left, mem_sampleLabels_right, Finset.mem_union] <;> tauto

def someSlot : Slot ↪ Option Slot := ⟨some, fun _ _ h => Option.some.inj h⟩

/-- If a set of old observations contains the full sampling context, the
conditionally independent added coordinates contribute additive entropy. -/
theorem copy_added_entropy (p : Law Ω) (x : ∀ i, Ω → V i)
    (ctx b s : Finset ι) (hs : ctx ⊆ s) (r : Finset Slot) :
    copiedProfile p x ctx b (oldLabels s ∪ sampleLabels b (r.map someSlot)) =
      profile p x s + (r.card : ℝ) * CircleInformation.cond (profile p x) b ctx := by
  let pick : ↥r ↪ Slot := ⟨Subtype.val, Subtype.val_injective⟩
  let selected := pick.trans someSlot
  have cover (i : Option Slot) : i ∈ r.map someSlot ↔ ∃ j, selected j = i := by
    constructor
    · intro hm
      obtain ⟨k,hk,hi⟩ := Finset.mem_map.mp hm
      exact ⟨⟨k,hk⟩,hi⟩
    · rintro ⟨⟨k,hk⟩,rfl⟩
      exact Finset.mem_map.mpr ⟨k,hk,rfl⟩
  let q := p.conditionalCopies (observe x ctx) (observe x b) Slot
  change q.entropy (observe (extendLabels x b) _) = _
  calc
    _ = q.entropy (fun w => (observe x s w.1, fun j => w.2 (pick j))) := by
      apply q.entropy_eq_of_fibers
      intro v w
      exact selectedFibers x b s (r.map someSlot) selected cover v w
    _ = _ := by
      have h := p.copy_observed_entropy (observe x ctx) (observe x b) (observe x s)
        (restrictView hs) (fun _ => rfl) pick
      rw [← profile_union p x ctx b, Fintype.card_coe, Finset.union_comm ctx b] at h
      simpa only [profile, CircleInformation.cond] using h

theorem copy_all_entropy (p : Law Ω) (x : ∀ i, Ω → V i) (ctx b : Finset ι) :
    copiedProfile p x ctx b (oldLabels ctx ∪ sampleLabels b Finset.univ) =
      profile p x ctx + 4 * CircleInformation.cond (profile p x) b ctx := by
  let q := p.conditionalCopies (observe x ctx) (observe x b) Slot
  let f : Ω × (Slot → (j : b) → V j) → ((j : ctx) → V j) × (Option Slot → (j : b) → V j) :=
    fun w => (observe x ctx w.1, Law.adjoinSample (observe x b w.1) w.2)
  have cover (i : Option Slot) : i ∈ (Finset.univ : Finset (Option Slot)) ↔ ∃ j, id j = i := by
    simp
  have hh : copiedProfile p x ctx b (oldLabels ctx ∪ sampleLabels b Finset.univ) =
      q.entropy f := by
    apply q.entropy_eq_of_fibers
    exact selectedFibers x b ctx Finset.univ id cover
  rw [hh, ← show (q.map f).entropy id = q.entropy f from q.entropy_map f id]
  rw [show q.map f = _ from p.copy_all_joint (observe x ctx) (observe x b),
    Law.entropy_extend, Law.entropy_map, Function.id_comp]
  simp only [Law.entropy_independent, Fintype.card_option, Fintype.card_fin]
  have extract (v : (j : ctx) → V j) :
      (p.map (observe x ctx)).weight v *
          ((↑(3 + 1 : ℕ) : ℝ) * (p.posterior (observe x ctx) (observe x b) v).entropy id) =
        (↑(3 + 1 : ℕ) : ℝ) * ((p.map (observe x ctx)).weight v *
          (p.posterior (observe x ctx) (observe x b) v).entropy id) := by ring
  rw [show (∑ v, (p.map (observe x ctx)).weight v *
        ((↑(3 + 1 : ℕ) : ℝ) * (p.posterior (observe x ctx) (observe x b) v).entropy id)) =
      (↑(3 + 1 : ℕ) : ℝ) * ∑ v, (p.map (observe x ctx)).weight v *
        (p.posterior (observe x ctx) (observe x b) v).entropy id by
    simp only [extract, Finset.mul_sum],
    Law.posterior_entropy_average, ← profile_union p x ctx b]
  rw [Finset.union_comm ctx b]
  norm_num [profile, CircleInformation.cond]

theorem selected_cond_eq (p : Law Ω) (x : ∀ i, Ω → V i)
    (ctx b s : Finset ι) (hs : s ⊆ ctx) (left right : Finset (Option Slot))
    (hcard : left.card = right.card) :
    CircleInformation.cond (copiedProfile p x ctx b) (sampleLabels b left) (oldLabels s) =
    CircleInformation.cond (copiedProfile p x ctx b) (sampleLabels b right) (oldLabels s) := by
  unfold CircleInformation.cond
  rw [Finset.union_comm (sampleLabels b left), Finset.union_comm (sampleLabels b right),
    selected_entropy_eq p x ctx b s hs left right hcard]

theorem selected_cmi_eq (p : Law Ω) (x : ∀ i, Ω → V i)
    (ctx b s : Finset ι) (hs : s ⊆ ctx) (left₁ right₁ left₂ right₂ : Finset (Option Slot))
    (hl : left₁.card = left₂.card) (hr : right₁.card = right₂.card)
    (hu : (left₁ ∪ right₁).card = (left₂ ∪ right₂).card) :
    CircleInformation.cmi (copiedProfile p x ctx b) (sampleLabels b left₁) (sampleLabels b right₁) (oldLabels s) =
    CircleInformation.cmi (copiedProfile p x ctx b) (sampleLabels b left₂) (sampleLabels b right₂) (oldLabels s) := by
  have h1 := selected_cond_eq p x ctx b s hs left₁ left₂ hl
  have h2 := selected_cond_eq p x ctx b s hs right₁ right₂ hr
  have h3 := selected_cond_eq p x ctx b s hs (left₁ ∪ right₁) (left₂ ∪ right₂) hu
  simp only [sampleLabels_union, CircleInformation.cond] at h1 h2 h3
  unfold CircleInformation.cmi
  linarith

open CircleInformation in
theorem copy_added_cond (p : Law Ω) (x : ∀ i, Ω → V i) (ctx b s : Finset ι)
    (hs : ctx ⊆ s) (r : Finset Slot) :
    CircleInformation.cond (copiedProfile p x ctx b) (sampleLabels b (r.map someSlot)) (oldLabels s) =
      (r.card : ℝ) * CircleInformation.cond (copiedProfile p x ctx b) (oldLabels b) (oldLabels ctx) := by
  unfold CircleInformation.cond
  rw [Finset.union_comm (sampleLabels b (r.map someSlot)), copy_added_entropy p x ctx b s hs,
    ← oldLabels_union]
  simp only [copiedProfile_old, CircleInformation.cond]
  ring

open CircleInformation in
theorem copy_added_cond_le (p : Law Ω) (x : ∀ i, Ω → V i) (ctx b s : Finset ι)
    (hs : s ⊆ ctx) (r : Finset Slot) :
    CircleInformation.cond (copiedProfile p x ctx b) (sampleLabels b (r.map someSlot)) (oldLabels s) ≤
      (r.card : ℝ) * CircleInformation.cond (copiedProfile p x ctx b) (oldLabels b) (oldLabels s) := by
  let h := copiedProfile p x ctx b
  have hh := copiedProfile_shannon p x ctx b
  change CircleInformation.cond h (sampleLabels b (r.map someSlot)) (oldLabels s) ≤
    (r.card : ℝ) * CircleInformation.cond h (oldLabels b) (oldLabels s)
  induction r using Finset.induction_on with
  | empty => simp [CircleInformation.cond, sampleLabels]
  | insert i r hi ih =>
    have same := selected_cond_eq p x ctx b s hs {some i} {none} (by simp)
    have sub := cond_subadditive h hh {Sum.inr i} (sampleLabels b (r.map someSlot)) (oldLabels s)
    have lifted : sampleLabels b ((insert i r).map someSlot) =
        {Sum.inr i} ∪ sampleLabels b (r.map someSlot) := by
      simp only [Finset.map_insert, sampleLabels, Finset.biUnion_insert]
      rfl
    rw [lifted, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    simp only [sampleLabels_some, sampleLabels_none] at same
    change CircleInformation.cond h {Sum.inr i} (oldLabels s) = CircleInformation.cond h (oldLabels b) (oldLabels s) at same
    rw [same] at sub
    linarith

open CircleInformation in
theorem copy_old_mutual_le (p : Law Ω) (x : ∀ i, Ω → V i) (ctx b lo hi : Finset ι)
    (hlo : lo ⊆ ctx) (hhi : ctx ⊆ hi) (r : Finset Slot) :
    cmi (copiedProfile p x ctx b) (sampleLabels b (r.map someSlot)) (oldLabels hi) (oldLabels lo) ≤
      (r.card : ℝ) * (CircleInformation.cond (copiedProfile p x ctx b) (oldLabels b) (oldLabels lo) -
        CircleInformation.cond (copiedProfile p x ctx b) (oldLabels b) (oldLabels ctx)) := by
  rw [mutual_cond, ← oldLabels_union, Finset.union_eq_left.mpr (hlo.trans hhi),
    copy_added_cond p x ctx b hi hhi r]
  have h := copy_added_cond_le p x ctx b lo hlo r
  linarith

#print axioms copiedProfile_old
#print axioms selected_entropy_eq
#print axioms copy_added_entropy
#print axioms copy_all_entropy

end CircleFiniteProbability
