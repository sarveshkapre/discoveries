import Std

/-!
The endpoint-choice problem after reducing a component to its cycle.
A relation describes allowed choices across a pair of marked edges.
A sparse set of forbidden pairs leaves at least one allowed partner
in each row and column. We include the case of a single forbidden pair.
-/
namespace MatchingParity

abbrev Link := Bool → Bool → Prop

def Open (r : Link) : Prop :=
  (∀ a, ∃ b, r a b) ∧ (∀ b, ∃ a, r a b)

def Step (b : Bool) : Link := fun x y => y = (x ^^ b)

def Along : List Link → Link
  | [],x,y => y = x
  | r :: rs,x,y => ∃ z, r x z ∧ Along rs z y

def parity : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ parity bs

theorem complete (r : Link) (h : Open r) :
    ∃ b, ∀ x, r x (x ^^ b) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ :=
    And.intro (h.1 false) (And.intro (h.1 true) (And.intro (h.2 false) (h.2 true)))
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | (refine ⟨false,?_⟩; intro z; cases z <;> assumption)
          | (refine ⟨true,?_⟩; intro z; cases z <;> assumption)

theorem path (rs : List Link) (h : ∀ r ∈ rs, Open r) :
    ∃ b, ∀ x, Along rs x (x ^^ b) := by
  induction rs with
  | nil => exact ⟨false,fun x => by cases x <;> rfl⟩
  | cons r rs ih =>
    obtain ⟨b,hb⟩ := complete r (h r (by simp))
    obtain ⟨c,hc⟩ := ih (fun a ha => h a (by simp [ha]))
    refine ⟨b ^^ c,fun x => ⟨_,hb x,?_⟩⟩
    rw [← Bool.xor_assoc]
    exact hc _

theorem one_partial (rs : List Link) (r : Link) (h : ∀ s ∈ rs, Open s)
    (p q : Bool) (partialLink : ∀ a b, (a,b) ≠ (p,q) → r a b) :
    ∃ x y, Along rs x y ∧ r y x := by
  obtain ⟨b,hb⟩ := path rs h
  refine ⟨!q,_,hb _,partialLink _ _ ?_⟩
  intro eq
  have : (!q) = q := congrArg Prod.snd eq
  cases q <;> contradiction

theorem rigid (bs : List Bool) (x y : Bool) :
    Along (bs.map Step) x y ↔ y = (x ^^ parity bs) := by
  induction bs generalizing x with
  | nil => cases x <;> rfl
  | cons b bs ih =>
    rw [List.map_cons,Along]
    change (∃ z, z = (x ^^ b) ∧ Along (bs.map Step) z y) ↔ _
    simp only [exists_eq_left,ih,parity,Bool.xor_assoc]

theorem cycle (bs : List Bool) :
    (∃ x, Along (bs.map Step) x x) ↔ parity bs = false := by
  simp only [rigid]
  cases parity bs <;> decide

#print axioms complete
#print axioms path
#print axioms one_partial
#print axioms rigid
#print axioms cycle

end MatchingParity
