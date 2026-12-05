import PrincipalLimit
import EmpiricalEntropyLaws

/-! Implement a principal extension as one joint finite law. The original
coordinates are block words and the new coordinate is the hash label. -/
namespace CsirmazAudit
open Filter Topology Real

def oldPart {P : Type} [Fintype P] [DecidableEq P] (S : Finset (Option P)) : Finset P :=
  Finset.univ.filter (fun i ↦ some i ∈ S)

@[simp] theorem mem_oldPart {P : Type} [Fintype P] [DecidableEq P]
    {S : Finset (Option P)} {i : P} : i ∈ oldPart S ↔ some i ∈ S := by
  simp [oldPart]

private def blockAlphabet {P : Type} (n d : ℕ) (G : Type) : Option P → Type
  | none => G
  | some _ => Fin n → Fin d

private noncomputable def hashLaw {P : Type} [Fintype P] [DecidableEq P]
    {n d : ℕ} (seed : Fin n → P → Fin d) (p : P)
    {G : Type} [Fintype G] [DecidableEq G]
    (hash : TypeClass ((fun x ↦ x p) ∘ seed) → G) : ObservationLaw (Option P) :=
  letI : Nonempty (TypeClass seed) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
  { Row := TypeClass seed
    finiteRow := inferInstance
    law := uniformLaw _
    Alphabet := blockAlphabet n d G
    finiteAlphabet := fun i ↦ by cases i <;> unfold blockAlphabet <;> infer_instance
    eqAlphabet := fun i ↦ by cases i <;> unfold blockAlphabet <;> infer_instance
    coordinate := fun
      | none, x => hash (TypeClass.project seed (fun x ↦ x p) x)
      | some i, x => fun t ↦ x.val t i }

private def extendView {P : Type} [Fintype P] [DecidableEq P]
    {n d : ℕ} {G : Type} (S : Finset (Option P))
    (old : Fin n → oldPart S → Fin d) (new : G) :
    (i : S) → blockAlphabet n d G i.val := fun i ↦
  match h : i.val with
  | none => new
  | some a => fun t ↦ old t ⟨a, mem_oldPart.mpr (h ▸ i.property)⟩

private theorem extendView_old_injective {P : Type} [Fintype P] [DecidableEq P]
    {n d : ℕ} {G : Type} (S : Finset (Option P))
    {x y : Fin n → oldPart S → Fin d} {u v : G}
    (eq : extendView S x u = extendView S y v) : x = y := by
  funext t a
  have ct := congrFun eq (⟨some a.val, mem_oldPart.mp a.property⟩ : S)
  exact congrFun ct t

private theorem extendView_new_injective {P : Type} [Fintype P] [DecidableEq P]
    {n d : ℕ} {G : Type} (S : Finset (Option P)) (yes : none ∈ S)
    {x y : Fin n → oldPart S → Fin d} {u v : G}
    (eq : extendView S x u = extendView S y v) : u = v :=
  congrFun eq (⟨none, yes⟩ : S)

private theorem extendView_old_only {P : Type} [Fintype P] [DecidableEq P]
    {n d : ℕ} {G : Type} (S : Finset (Option P)) (no : none ∉ S)
    (x : Fin n → oldPart S → Fin d) (u v : G) :
    extendView S x u = extendView S x v := by
  funext i
  rcases i with ⟨i, hi⟩
  cases i with
  | none => exact (no hi).elim
  | some a => rfl

private theorem hashLaw_restrict {P : Type} [Fintype P] [DecidableEq P]
    {n d : ℕ} (seed : Fin n → P → Fin d) (p : P)
    {G : Type} [Fintype G] [DecidableEq G]
    (hash : TypeClass ((fun x ↦ x p) ∘ seed) → G) (S : Finset (Option P))
    (x : TypeClass seed) :
    (hashLaw seed p hash).restrict S x =
      extendView S ((TypeClass.project seed (restrictRow (oldPart S)) x).val)
        (hash (TypeClass.project seed (fun x ↦ x p) x)) := by
  funext i
  rcases i with ⟨i, hi⟩
  cases i <;> rfl

set_option maxHeartbeats 1100000 in
private theorem hashLaw_old_profile {P : Type} [Fintype P] [DecidableEq P]
    {n d : ℕ} (seed : Fin n → P → Fin d) (p : P)
    {G : Type} [Fintype G] [DecidableEq G] [Nonempty G]
    (hash : TypeClass ((fun x ↦ x p) ∘ seed) → G) (S : Finset (Option P)) (no : none ∉ S) :
    (hashLaw seed p hash).profile S =
      log (Fintype.card (TypeClass (restrictRow (oldPart S) ∘ seed))) := by
  classical
  let g := restrictRow (a := d) (oldPart S)
  let proj := TypeClass.project seed g
  let D := hashLaw seed p hash
  have : Nonempty (TypeClass seed) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
  let e : TypeClass (g ∘ seed) ↪ ((i : S) → D.Alphabet i.val) :=
    ⟨fun old ↦ extendView S old.val (Classical.arbitrary G),
      fun _ _ eq ↦ Subtype.ext (extendView_old_injective S eq)⟩
  have factor : (show TypeClass seed → _ from D.restrict S) = e ∘ proj := by
    funext x
    exact (hashLaw_restrict seed p hash S x).trans (extendView_old_only S no _ _ _)
  change entropy (margin (show TypeClass seed → _ from D.restrict S)
    (uniformLaw (TypeClass seed)).prob) = _
  have relabel := entropy_margin_embedding proj e (uniformLaw (TypeClass seed)).prob
  refine (congrArg (fun f : TypeClass seed → (i : S) → D.Alphabet i.val ↦
    entropy (margin f (uniformLaw (TypeClass seed)).prob)) factor).trans (relabel.trans ?_)
  have m := funext (uniform_typeclass_projection seed g)
  rw [m]
  have : Nonempty (TypeClass (g ∘ seed)) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
  exact uniform_entropy _

set_option maxHeartbeats 1100000 in
private theorem hashLaw_new_profile {P : Type} [Fintype P] [DecidableEq P]
    {n d : ℕ} (seed : Fin n → P → Fin d) (p : P)
    {G : Type} [Fintype G] [DecidableEq G]
    (hash : TypeClass ((fun x ↦ x p) ∘ seed) → G) (S : Finset (Option P)) (yes : none ∈ S) :
    letI : Nonempty (TypeClass seed) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
    (hashLaw seed p hash).profile S =
      entropy (margin (fun x : TypeClass seed ↦
        (TypeClass.project seed (restrictRow (oldPart S)) x, hash (TypeClass.project seed (fun x ↦ x p) x)))
        (uniformLaw (TypeClass seed)).prob) := by
  classical
  let g := restrictRow (a := d) (oldPart S)
  let D := hashLaw seed p hash
  have : Nonempty (TypeClass seed) := ⟨⟨_, Equiv.refl _, rfl⟩⟩
  let proj (x : TypeClass seed) :=
    (TypeClass.project seed g x, hash (TypeClass.project seed (fun x ↦ x p) x))
  let e : TypeClass (g ∘ seed) × G ↪ ((i : S) → D.Alphabet i.val) :=
    ⟨fun z ↦ extendView S z.1.val z.2, fun _ _ eq ↦ Prod.ext
      (Subtype.ext (extendView_old_injective S eq)) (extendView_new_injective S yes eq)⟩
  have factor : (show TypeClass seed → _ from D.restrict S) = e ∘ proj :=
    funext (hashLaw_restrict seed p hash S)
  change entropy (margin (show TypeClass seed → _ from D.restrict S)
    (uniformLaw (TypeClass seed)).prob) = _
  exact (congrArg (fun f : TypeClass seed → (i : S) → D.Alphabet i.val ↦
    entropy (margin f (uniformLaw (TypeClass seed)).prob)) factor).trans
      (entropy_margin_embedding proj e (uniformLaw (TypeClass seed)).prob)

def principalProfile {P : Type} [Fintype P] [DecidableEq P]
    (h : Finset P → ℝ) (p : P) (α : ℝ) (S : Finset (Option P)) : ℝ :=
  if none ∈ S then min (h (insert p (oldPart S))) (h (oldPart S) + α)
  else h (oldPart S)

theorem principal_word_profile {P : Type} [Fintype P] [DecidableEq P] {d denom : ℕ}
    (word : Fin denom → P → Fin d) (hd : 0 < denom) (p : P) (α : ℝ) (hα : 0 ≤ α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (scale : ℝ) (D : ObservationLaw (Option P)), 0 < scale ∧
      ∀ S : Finset (Option P),
        |D.profile S / scale -
          principalProfile (fun A ↦ empiricalEntropy (restrictRow A ∘ word)) p α S| < ε := by
  classical
  have old : ∀ᶠ n : ℕ in atTop, ∀ A : Finset P,
      |log (Fintype.card (TypeClass (repeatedWord (restrictRow A ∘ word) n))) /
        ((n : ℝ) * denom) - empiricalEntropy (restrictRow A ∘ word)| < ε := by
    rw [eventually_all]
    intro A
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
      (repeated_typeclass_rate (restrictRow A ∘ word)) ε hε
  have new := principal_typeclass_limit word hd (fun x ↦ x p)
    (fun A : Finset P ↦ restrictRow A) α hα ε hε
  have existsGood := (old.and (new.and (eventually_gt_atTop (0 : ℕ)))).exists
  obtain ⟨n, unchanged, extension, hn⟩ := existsGood
  let seed := repeatedWord word n
  obtain ⟨hash, estimates⟩ := extension
  refine ⟨(n : ℝ) * denom, hashLaw seed p hash,
    mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd), fun S ↦ ?_⟩
  by_cases member : none ∈ S
  · rw [principalProfile, if_pos member, hashLaw_new_profile seed p hash S member]
    have step := estimates (oldPart S)
    rw [empiricalEntropy_with_coordinate hd word p (oldPart S)] at step
    exact step
  · rw [principalProfile, if_neg member, hashLaw_old_profile seed p hash S member]
    exact unchanged (oldPart S)

#print axioms principal_word_profile
end CsirmazAudit
