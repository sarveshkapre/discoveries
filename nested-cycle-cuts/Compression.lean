module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Rev

@[expose] public section

/-!
Alternating coordinate compression for directed cuts on finite shift graphs.
All input tuples have equal weight and may have repeated symbols.
-/
namespace Shift
open Finset Function
open scoped Classical
noncomputable section

abbrev Word (q m : ℕ) := Fin m → Fin q
abbrev Rule (q m : ℕ) := Word q m → Prop
variable {q m : ℕ}

def count {α : Type} [Fintype α] (P : α → Prop) : ℕ := (univ.filter P).card

lemma count_mono {α : Type} [Fintype α] {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : count P ≤ count Q := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩

lemma count_neg (P : Fin q → Prop) : count P + count (fun x => ¬ P x) = q := by
  unfold count
  rw [card_filter_add_card_filter_not, card_fin]

lemma count_le (P : Fin q → Prop) : count P ≤ q := by
  have := count_neg P
  omega

def rank (dir : Bool) (x : Fin q) : Fin q := if dir then x.rev else x

lemma rank_flip (dir : Bool) (x : Fin q) :
    (rank (!dir) x).val + (rank dir x).val + 1 = q := by
  cases dir <;> simp [rank, Fin.val_rev] <;> omega

lemma rank_twice (dir : Bool) (x : Fin q) : rank dir (rank dir x) = x := by
  cases dir <;> simp [rank]

lemma count_as (P : Fin q → Prop) [DecidablePred P] :
    count P = (univ.filter P).card := by
  unfold count
  congr 1
  ext x
  simp only [mem_filter]

lemma count_initial (dir : Bool) {n : ℕ} (hn : n ≤ q) :
    count (fun x : Fin q => (rank dir x).val < n) = n := by
  rw [count_as]
  conv => rhs; rw [← card_range n]
  refine card_bij (fun x _ => (rank dir x).val) ?_ ?_ ?_
  · intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  · intro x _ y _ e
    exact (show Involutive (rank dir : Fin q → Fin q) from rank_twice dir).injective
      (Fin.ext e)
  · intro i hi
    have lt := mem_range.mp hi
    let y : Fin q := ⟨i, by omega⟩
    refine ⟨rank dir y, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simp only [rank_twice]; exact lt
    · simp only [rank_twice]; rfl

def rearrange (dir : Bool) (P : Fin q → Prop) (v : Fin q) : Prop :=
  (rank dir v).val < count P

lemma opp (dir : Bool) (P : Fin q → Prop) (v : Fin q) :
    ¬ rearrange (!dir) P v ↔ rearrange dir (fun x => ¬ P x) v := by
  have := count_neg P
  have := rank_flip dir v
  unfold rearrange
  omega

lemma interval_cut (dir : Bool) (P Q : Fin q → Prop) :
    count (fun x => P x ∧ ¬ Q x) ≤
    count (fun x => rearrange dir P x ∧ ¬ rearrange (!dir) Q x) := by
  let a := count P
  let b := count (fun x => ¬ Q x)
  have small : count (fun x => P x ∧ ¬ Q x) ≤ min a b :=
    le_min (count_mono fun _ h => h.1) (count_mono fun _ h => h.2)
  have he : count (fun x : Fin q => (rank dir x).val < min a b) = min a b :=
    count_initial dir ((min_le_left a b).trans (count_le P))
  refine small.trans (he.ge.trans (count_mono ?_))
  intro x hx
  exact ⟨(lt_min_iff.mp hx).1, (opp dir Q x).mpr (lt_min_iff.mp hx).2⟩

def fiber (P : Rule q m) (i : Fin m) (x : Word q m) (a : Fin q) : Prop :=
  P (update x i a)

def compress (P : Rule q m) (i : Fin m) (dir : Bool) : Rule q m :=
  fun x => rearrange dir (fiber P i x) (x i)

lemma compressed_fiber (P : Rule q m) (i : Fin m) (dir : Bool) (x : Word q m) :
    fiber (compress P i dir) i x = rearrange dir (fiber P i x) := by
  funext a
  have h : fiber P i (update x i a) = fiber P i x := by
    funext b
    simp only [fiber, update_idem]
  change rearrange dir (fiber P i (update x i a)) (update x i a i) = _
  rw [h, update_self]

def exchange (i : Fin m) (p : Word q m × Fin q) : Word q m × Fin q :=
  (update p.1 i p.2, p.1 i)

lemma exchange_twice (i : Fin m) : Involutive (exchange (q := q) i) := by
  rintro ⟨x,v⟩
  simp [exchange, update_idem]

lemma fiber_count (P : Rule q m) (i : Fin m) :
    (∑ x, count (fiber P i x)) = count P * q := by
  let e := (exchange_twice (q := q) i).toPerm
  have h := Equiv.sum_comp e (fun p : Word q m × Fin q => if P p.1 then 1 else (0:ℕ))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [e, Involutive.toPerm, Equiv.coe_fn_mk, exchange] at h
  simp only [count, card_filter, fiber]
  refine h.trans ?_
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  change (∑ _v : Fin q, if P x then 1 else (0:ℕ)) = _
  simp only [sum_const, card_fin, nsmul_eq_mul, Nat.cast_id, mul_comm]

lemma mass (hq : 0 < q) (P : Rule q m) (i : Fin m) (dir : Bool) :
    count (compress P i dir) = count P := by
  apply Nat.eq_of_mul_eq_mul_right hq
  rw [← fiber_count _ i, ← fiber_count P i]
  apply sum_congr rfl
  intro x _
  rw [compressed_fiber]
  exact count_initial dir (count_le _)

def cut (P Q : Rule q m) := count fun x => P x ∧ ¬ Q x

lemma step (hq : 0 < q) (P Q : Rule q m) (i : Fin m) (dir : Bool) :
    cut P Q ≤ cut (compress P i dir) (compress Q i (!dir)) := by
  unfold cut
  apply Nat.le_of_mul_le_mul_right _ hq
  rw [← fiber_count _ i, ← fiber_count _ i]
  apply sum_le_sum
  intro x _
  change count (fun a => fiber P i x a ∧ ¬ fiber Q i x a) ≤
    count (fun a => fiber (compress P i dir) i x a ∧ ¬ fiber (compress Q i (!dir)) i x a)
  simp only [compressed_fiber]
  exact interval_cut dir _ _

end
end Shift
