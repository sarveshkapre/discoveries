import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma

/-!
# Decorated paths and formal cancellation for Sulanke's recurrence

The README constructs an augmented equivalence from the tableau algorithm
and stars in marked bins. This file isolates the finite operations that
turn it into a bijection at one ascent count. No numerical form of the
Narayana recurrence is required as a hypothesis.
-/

namespace Narayana

open Finset

section Matching

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [Nonempty I]

/-- Divide an auxiliary label out of a bijection, only using pairs actually
connected by the input map. Parallel edges are allowed. -/
theorem matched (e : A × I ≃ B × I) :
    ∃ f : A ≃ B, ∀ a, ∃ i, (e (a, i)).1 = f a := by
  classical
  let target (a : A) := univ.image (fun i => (e (a, i)).1)
  have size : Fintype.card A = Fintype.card B := by
    have same := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_prod] at same
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos same
  have hall (s : Finset A) : s.card ≤ (s.biUnion target).card := by
    have h : ((s ×ˢ (univ : Finset I)).image e) ⊆ (s.biUnion target) ×ˢ univ := by
      intro y hy
      obtain ⟨⟨x, i⟩, hx, rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨x, (mem_product.mp hx).1,
        mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩, mem_univ _⟩
    have le := card_le_card h
    rw [card_image_of_injective _ e.injective, card_product, card_product, card_univ] at le
    exact Nat.le_of_mul_le_mul_right le Fintype.card_pos
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' target).mp hall
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf, size⟩), ?_⟩
  intro x
  obtain ⟨i, _, hi⟩ := mem_image.mp (h x)
  exact ⟨i, hi⟩

end Matching

section Cancellation

variable {A B : Type}

private def lastLabel (A : Type) (n : ℕ) : A ⊕ Fin (n + 1) ≃ Option (A ⊕ Fin n) :=
  (Equiv.sumCongr (Equiv.refl A) ((finSuccEquiv n).trans (Equiv.optionEquivSumPUnit.{0,0} _))).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.optionEquivSumPUnit _).symm)

/-- Splice out a matched pair, using the edge from the removed label
whenever a remaining point would have mapped to that label. -/
def splice : (n : ℕ) → (A ⊕ Fin n ≃ B ⊕ Fin n) → A ≃ B
  | 0, e => (Equiv.sumEmpty _ _).symm.trans (e.trans (Equiv.sumEmpty _ _))
  | n + 1, e => splice n (Equiv.removeNone
      ((lastLabel A n).symm.trans (e.trans (lastLabel B n))))

noncomputable def cancel {U V : Type} [Fintype U] (e : A ⊕ U ≃ B ⊕ V) (prev : U ≃ V) :
    A ≃ B :=
  let tag := Fintype.equivFin U
  splice _ ((Equiv.sumCongr (Equiv.refl A) tag.symm).trans
    (e.trans (Equiv.sumCongr (Equiv.refl B) (prev.symm.trans tag))))

end Cancellation

/-- All lower indices, each with independent slack data. -/
abbrev Lower (A S : ℕ → Type) (m : ℕ) :=
  Σ i : Fin m, A i.val × S (m - i.val)

abbrev Augmented (A S : ℕ → Type) (m : ℕ) :=
  A m ⊕ Lower A S m

variable {A B S I : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [∀ i, Fintype (S i)] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

/-- Construct the level-m bijection using only smaller levels, the equivalences
on augmented objects, and their auxiliary labels. -/
noncomputable def extract
    (e : ∀ m, Augmented A S m × I m ≃ Augmented B S m × I m) (m : ℕ) : A m ≃ B m :=
  cancel (Classical.choose (matched (e m))) (Equiv.sigmaCongrRight fun i : Fin m =>
    Equiv.prodCongr (extract e i.val) (Equiv.refl (S (m - i.val))))
termination_by m
decreasing_by exact i.isLt

section Bins

/-- One initial run of stars, and a run after each mark. -/
structure Bins (ι : Type) where
  first : ι → ℕ
  following : ι → List ℕ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def stars (x : Bins ι) := ∑ i, (x.first i + (x.following i).sum)
def marks (x : Bins ι) := ∑ i, (x.following i).length

def active (special : Finset ι) (x : Bins ι) :=
  special.filter fun i => 0 < (x.following i).length

def charge (special : Finset ι) (x : Bins ι) (i : ι) :=
  if i ∈ active special x then 1 else 0

def Admissible (special : Finset ι) (x : Bins ι) : Prop :=
  ∀ i, charge special x i ≤ x.first i

def compress (special : Finset ι) (x : Bins ι) : Bins ι :=
  ⟨fun i => x.first i - charge special x i, x.following⟩

def restore (special : Finset ι) (x : Bins ι) : Bins ι :=
  ⟨fun i => x.first i + charge special x i, x.following⟩

variable (special : Finset ι)

private theorem total_charge (x : Bins ι) :
    ∑ i, charge special x i = (active special x).card := by
  simp [charge, ← sum_filter]

theorem restore_stars (x : Bins ι) :
    stars (restore special x) = stars x + (active special x).card := by
  rw [← total_charge]
  simp only [restore, stars, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by omega

omit [Fintype ι] in
private theorem undo (x : Bins ι) (h : Admissible special x) :
    restore special (compress special x) = x := by
  have e : (fun i => x.first i - charge special x i + charge special x i) = x.first :=
    funext fun i => Nat.sub_add_cancel (h i)
  change Bins.mk (fun i => x.first i - charge special x i + charge special x i) x.following = x
  rw [e]

/-- Remove one compulsory star from every marked special bin. The number of
removed stars becomes the increment of the ascent index. -/
def shift (d j M : ℕ) :
    {x : Bins ι // Admissible special x ∧ marks x = d ∧ j + stars x = M} ≃
    {x : Bins ι // marks x = d ∧ j + (active special x).card + stars x = M} where
  toFun x := ⟨compress special x.val, x.property.2.1, by
    have h := restore_stars special (compress special x.val)
    rw [undo special x.val x.property.1] at h
    have := x.property.2.2
    omega⟩
  invFun x := ⟨restore special x.val, fun i => by
    change charge special x.val i ≤ x.val.first i + charge special x.val i
    omega, x.property.1, by rw [restore_stars]; have := x.property.2; omega⟩
  left_inv x := Subtype.ext (undo special x.val x.property.1)
  right_inv x := by
    apply Subtype.ext
    change Bins.mk (fun i => x.val.first i + charge special x.val i - charge special x.val i)
      x.val.following = x.val
    simp

/-- The marks left after placing one in each active bin have only
ordinary and active bins available. -/
theorem distribute (x : Bins ι) :
    let left := fun i => (x.following i).length - charge special x i
    (active special x).card + (∑ i, left i) = marks x ∧
    ∀ i ∈ special, i ∉ active special x → left i = 0 := by
  dsimp only
  constructor
  · rw [← total_charge, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => Nat.add_sub_of_le ?_
    unfold charge
    split
    · rename_i h
      exact (mem_filter.mp h).2
    · exact Nat.zero_le _
  · intro i hs hn
    have e : (x.following i).length = 0 := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨hs, Nat.pos_of_ne_zero h⟩)
    simp [e]

omit [DecidableEq ι] in
/-- There are exactly r+d+1 slots for the remaining stars, counting
the head of every bin and one additional slot for every mark. -/
theorem slots (x : Bins ι) : ∑ i, (1 + (x.following i).length) =
    Fintype.card ι + marks x := by simp [sum_add_distrib, marks]

end Bins

/-! ## The path types for the application -/

section Application

open scoped Classical

abbrev Word (d n : ℕ) := Fin (d * n) → Fin d

def occurrences {d n : ℕ} (p : Word d n) (x : Fin d) (t : ℕ) :=
  #{i | i.val < t ∧ p i = x}

def ascents {d n : ℕ} (p : Word d n) :=
  #{i | ∃ j : Fin (d * n), j.val = i.val + 1 ∧ p i < p j}

abbrev Paths (d n k : ℕ) :=
  {p : Word d n // (∀ x, occurrences p x (d * n) = n) ∧
    (∀ x y, x ≤ y → ∀ t : Fin (d * n + 1), occurrences p x t.val ≤ occurrences p y t.val) ∧
    ascents p = k}

abbrev Subsets (N h : ℕ) := {s : Finset (Fin N) // s.card = h}

abbrev Left (d n k : ℕ) := Paths d n k × Subsets (n + d - 1) d

abbrev Right (d n k : ℕ) :=
  Σ h : Fin (min d k + 1), Paths d (n - 1) (k - h.val) ×
    Subsets ((d - 1) * (n - 1) - (k - h.val)) h.val ×
    Subsets (n + k + d - h.val - 1) (d - h.val)

abbrev Slack (d n m : ℕ) :=
  {c : Fin (d * n + 1) → Fin (m + 1) // (∑ i, (c i).val) = m}

/-- Specialize the cancellation algorithm to the two sides of the question.
The input equivalence is the tableau and marked-bin construction in the README. -/
noncomputable def pathBijection (d n : ℕ) (J : ℕ → Type) [∀ m, Fintype (J m)]
    [∀ m, Nonempty (J m)]
    (aug : ∀ m, Augmented (Left d n) (Slack d n) m × J m ≃
      Augmented (Right d n) (Slack d n) m × J m) (k : ℕ) : Left d n k ≃ Right d n k :=
  extract aug k

end Application

end Narayana
