module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

namespace FourTriples

open Finset

abbrev Position := Fin 4
abbrev Digit := Fin 3
abbrev BaseSeed := Digit × Bool
abbrev Input := Position → BaseSeed
abbrev Symbol (i : Position) := {r : Position // r ≠ i} → Digit
abbrev Word := (i : Position) → Symbol i

def ternaryWord (r : BaseSeed) : Digit → Digit :=
  let s : Digit := if r.2 then 1 else 0
  ![r.1, r.1 + s, r.1 + s + s]

def ternaryPair (a b x y : Digit) : Prop :=
  ∃ r : BaseSeed, ternaryWord r a = x ∧ ternaryWord r b = y

instance (a b x y : Digit) : Decidable (ternaryPair a b x y) := by
  unfold ternaryPair
  infer_instance

theorem ternary_extend :
    ∀ (I : Finset Digit) (w : Digit → Digit),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ternaryPair i j (w i) (w j)) →
      ∃ r : BaseSeed, ∀ i ∈ I, ternaryWord r i = w i := by decide +kernel

private theorem ternary_distance :
    ∀ r s : BaseSeed, r ≠ s → ∃ a b : Digit, a ≠ b ∧
      ternaryWord r a ≠ ternaryWord s a ∧ ternaryWord r b ≠ ternaryWord s b := by
  decide +kernel

def placed (r : Position) (t : Digit) : {i : Position // i ≠ r} :=
  ⟨r.succAbove t, Fin.succAbove_ne r t⟩

theorem localIndex_lt (r : Position) (i : {j : Position // j ≠ r}) :
    (if i.val.val < r.val then i.val.val else i.val.val - 1) < 3 := by
  have hi := i.val.isLt
  have hr := r.isLt
  have hne := i.property
  have hval : i.val.val ≠ r.val := fun h => hne (Fin.ext h)
  split <;> omega

def localIndex (r : Position) (i : {j : Position // j ≠ r}) : Digit :=
  ⟨if i.val.val < r.val then i.val.val else i.val.val - 1, localIndex_lt r i⟩

@[simp] theorem localIndex_placed : ∀ r t, localIndex r (placed r t) = t := by decide +kernel

@[simp] theorem placed_localIndex :
    ∀ r i, placed r (localIndex r i) = i := by decide +kernel

def encode (s : Input) : Word :=
  fun i r => ternaryWord (s r.val) (localIndex r.val ⟨i, Ne.symm r.property⟩)

def component (w : Word) (r : Position) (t : Digit) : Digit :=
  w (placed r t).val ⟨r, Ne.symm (placed r t).property⟩

@[simp] theorem component_encode (s : Input) (r : Position) (t : Digit) :
    component (encode s) r t = ternaryWord (s r) t := by simp [component, encode]

/-- Check the two components stored at both positions. -/
def pairCheck (i j : Position) (x : Symbol i) (y : Symbol j) : Prop :=
  ∀ r : Position, ∀ (hi : i ≠ r) (hj : j ≠ r),
    ternaryPair (localIndex r ⟨i,hi⟩) (localIndex r ⟨j,hj⟩)
      (x ⟨r,Ne.symm hi⟩) (y ⟨r,Ne.symm hj⟩)

abbrev compatible (w : Word) (i j : Position) : Prop :=
  pairCheck i j (w i) (w j)

theorem encode_compatible (s : Input) (i j : Position) : compatible (encode s) i j := by
  intro r hi hj
  exact ⟨s r,rfl,rfl⟩

/-- Every pairwise consistent partial assignment extends, also below the
three-position threshold required by the conjecture. -/
theorem partial_extension (w : Word) (I : Finset Position)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → compatible w i j) :
    ∃ s : Input, ∀ i ∈ I, encode s i = w i := by
  classical
  let observed (r : Position) : Finset Digit :=
    univ.filter fun t => (placed r t).val ∈ I
  have local_extensions (r : Position) :
      ∃ s : BaseSeed, ∀ a ∈ observed r, ternaryWord s a = component w r a := by
    apply ternary_extend (observed r) (component w r)
    intro a ha b hb hab
    have ma : (placed r a).val ∈ I := (mem_filter.mp ha).2
    have mb : (placed r b).val ∈ I := (mem_filter.mp hb).2
    have ab : (placed r a).val ≠ (placed r b).val :=
      Fin.succAbove_right_injective.ne hab
    have q := h _ ma _ mb ab r (placed r a).property (placed r b).property
    simpa [component] using q
  choose s hs using local_extensions
  refine ⟨s, ?_⟩
  intro i hi
  funext r
  let p : {j : Position // j ≠ r.val} := ⟨i,Ne.symm r.property⟩
  have active : localIndex r.val p ∈ observed r.val := by
    simp [observed, p, hi]
  have at_position : component w r.val (localIndex r.val p) = w i r :=
    congrArg (fun v : {j : Position // j ≠ r.val} =>
      w v.val ⟨r.val, Ne.symm v.property⟩) (placed_localIndex r.val p)
  exact (hs r.val _ active).trans at_position

theorem pair_is_projection (w : Word) (i j : Position) (_ij : i ≠ j) :
    compatible w i j ↔ ∃ s : Input, encode s i = w i ∧ encode s j = w j := by
  constructor
  · intro h
    have reverse : compatible w j i := by
      intro r hi hj
      obtain ⟨s, eq1, eq2⟩ := h r hj hi
      exact ⟨s,eq2,eq1⟩
    have hp : ∀ a ∈ ({i,j} : Finset Position),
        ∀ b ∈ ({i,j} : Finset Position), a ≠ b → compatible w a b := by
      intro a ha b hb hne
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact h
      · exact reverse
      · exact (hne rfl).elim
    obtain ⟨s, hs⟩ := partial_extension w {i,j} hp
    exact ⟨s, hs i (by simp), hs j (by simp)⟩
  · rintro ⟨s, hi, hj⟩ r hir hjr
    rw [← hi, ← hj]
    exact encode_compatible s i j r hir hjr

def distance (x y : Word) : ℕ := (univ.filter fun i => x i ≠ y i).card

theorem distance_at_least_two (s t : Input) (hne : s ≠ t) :
    2 ≤ distance (encode s) (encode t) := by
  classical
  have exists_ne : ∃ r, s r ≠ t r := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨r, hr⟩ := exists_ne
  obtain ⟨a,b,hab,ha,hb⟩ := ternary_distance (s r) (t r) hr
  have diff (c : Digit) (hc : ternaryWord (s r) c ≠ ternaryWord (t r) c) :
      encode s (placed r c).val ≠ encode t (placed r c).val := by
    intro same
    apply hc
    calc
      _ = component (encode s) r c := (component_encode s r c).symm
      _ = component (encode t) r c := congrFun same ⟨r,Ne.symm (placed r c).property⟩
      _ = _ := component_encode t r c
  let i : Position := (placed r a).val
  let j : Position := (placed r b).val
  have ij : i ≠ j := Fin.succAbove_right_injective.ne hab
  have contained : ({i,j} : Finset Position) ⊆
      univ.filter (fun v => encode s v ≠ encode t v) := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, diff a ha⟩
    · exact mem_filter.mpr ⟨mem_univ _, diff b hb⟩
  exact (show 2 = ({i,j} : Finset Position).card by simp [ij]).le.trans
    (card_le_card contained)

def zeroInput : Input := fun _ => (0,false)
def changedInput : Input := fun i => (0,decide (i = 0))

theorem distance_two_witness : ∃ s t : Input, distance (encode s) (encode t) = 2 :=
  ⟨zeroInput, changedInput, by decide +kernel⟩

theorem encode_injective : Function.Injective encode := by
  intro s t e
  by_contra ne
  have d := distance_at_least_two s t ne
  simp [e, distance] at d

theorem alphabet_card : ∀ i, Fintype.card (Symbol i) = 27 := by
  decide +kernel

theorem input_card : Fintype.card Input = 1296 := by
  rw [Fintype.card_pi_const]
  decide +kernel

#print axioms partial_extension
#print axioms distance_at_least_two
#print axioms distance_two_witness

end FourTriples
