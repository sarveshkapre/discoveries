module

public import Compression

@[expose] public section

namespace Shift
open Finset Function
open scoped Classical
noncomputable section

variable {q m n : ℕ}

/-- Direction of movement towards the segment containing the ones.
Even coordinates favour small letters, odd coordinates favour large ones. -/
def direction : ℕ → Bool
  | 0 => false
  | i+1 => !(direction i)

def OrderedAt (P : Rule q m) (i : Fin m) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) →
    (rank (direction i.val) (x i)).val ≤ (rank (direction i.val) (y i)).val →
    P y → P x

def Alternating (P : Rule q m) : Prop := ∀ i, OrderedAt P i

lemma correct (P : Rule q m) (i : Fin m) :
    OrderedAt (compress P i (direction i.val)) i := by
  intro x y hxy hr hy
  have he : fiber P i x = fiber P i y := by
    funext a
    have same : update x i a = update y i a := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp only [update_of_ne h, hxy j h]
    exact congrArg P same
  unfold compress rearrange at *
  rw [he]
  exact lt_of_le_of_lt hr hy

lemma remains (P : Rule q m) (i j : Fin m) (dir : Bool) (hne : j ≠ i)
    (old : OrderedAt P j) : OrderedAt (compress P i dir) j := by
  intro x y hxy hr hy
  have hc : count (fiber P i y) ≤ count (fiber P i x) := by
    apply count_mono
    intro v hv
    apply old (update x i v) (update y i v) _ _ hv
    · intro k hk
      by_cases e : k = i
      · subst k; simp
      · simp only [update_of_ne e, hxy k hk]
    · simpa only [update_of_ne hne] using hr
  unfold compress rearrange at *
  rw [hxy i hne.symm]
  exact lt_of_lt_of_le hy hc

/-- Compress the first k coordinates, in index order. -/
def sweep (P : Rule q m) : ℕ → Rule q m
  | 0 => P
  | i+1 => if h : i < m then compress (sweep P i) ⟨i,h⟩ (direction i) else sweep P i

lemma sweep_mass (hq : 0 < q) (P : Rule q m) (k : ℕ) :
    count (sweep P k) = count P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sweep]
    split
    · exact (mass hq _ _ _).trans ih
    · exact ih

lemma swept (P : Rule q m) (k : ℕ) (i : Fin m) (hi : i.val < k) :
    OrderedAt (sweep P k) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sweep]
    split
    next h =>
      by_cases e : i = ⟨k,h⟩
      · subst i; exact correct _ _
      · have neq : i.val ≠ k := fun he => e (Fin.ext he)
        exact remains _ _ _ _ e (ih (by omega))
    next h => exact ih (by omega)

def restrict (σ : Fin m → Fin n) (P : Rule q m) : Rule q n :=
  fun x => P (x ∘ σ)

lemma restrict_inside (σ : Fin m → Fin n) (hi : Injective σ) (P : Rule q m)
    (i : Fin m) (dir : Bool) :
    compress (restrict σ P) (σ i) dir = restrict σ (compress P i dir) := by
  funext x
  have he : fiber (restrict σ P) (σ i) x = fiber P i (x ∘ σ) := by
    funext v
    unfold fiber restrict
    rw [update_comp_eq_of_injective x hi]
  change rearrange dir _ (x (σ i)) = rearrange dir _ ((x ∘ σ) i)
  rw [he]
  rfl

lemma restrict_outside (σ : Fin m → Fin n) (P : Rule q m)
    (i : Fin n) (ho : ∀ j, σ j ≠ i) (dir : Bool) :
    compress (restrict σ P) i dir = restrict σ P := by
  funext x
  have he : fiber (restrict σ P) i x = fun _ => restrict σ P x := by
    funext v
    have hs : update x i v ∘ σ = x ∘ σ := by
      funext j
      exact update_of_ne (ho j) v x
    exact congrArg P hs
  unfold compress rearrange
  rw [he]
  by_cases h : restrict σ P x
  · simp only [h, count, filter_true, card_fin]
    exact propext (iff_true_intro (rank dir (x i)).isLt)
  · simp [h, count]

def left (P : Rule q m) : Rule q (m+1) := restrict Fin.castSucc P
def right (P : Rule q m) : Rule q (m+1) := restrict Fin.succ P

/-- Directed 1-to-0 cut count, with every (m+1)-tuple counted once. -/
def score (P : Rule q m) : ℕ := cut (left P) (right P)

lemma move_left (P : Rule q m) (i : Fin (m+1)) :
    compress (left (sweep P i.val)) i (direction i.val) =
      left (sweep P (i.val+1)) := by
  rw [sweep]
  split
  next h =>
    exact restrict_inside Fin.castSucc (Fin.castSucc_injective m) _
      (⟨i.val,h⟩ : Fin m) _
  next h => exact restrict_outside Fin.castSucc _ i (fun j he => by have hv : j.val = i.val := congrArg Fin.val he; omega) _

lemma move_right (P : Rule q m) (i : Fin (m+1)) :
    compress (right (sweep P (i.val-1))) i (!(direction i.val)) =
      right (sweep P i.val) := by
  obtain ⟨_ | k,h⟩ := i
  · exact restrict_outside Fin.succ _ (0 : Fin (m+1)) (fun j => by simp) _
  · change compress (right (sweep P k)) ⟨k+1,h⟩ (!(direction (k+1))) =
      right (sweep P (k+1))
    have hk : k < m := by omega
    rw [direction, Bool.not_not, sweep, dif_pos hk]
    exact restrict_inside Fin.succ (Fin.succ_injective m) _ (⟨k,hk⟩ : Fin m) _

lemma pipeline (hq : 0 < q) (P : Rule q m) (k : ℕ) (hk : k ≤ m+1) :
    score P ≤ cut (left (sweep P k)) (right (sweep P (k-1))) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    let i : Fin (m+1) := ⟨k,hk⟩
    have hs := step hq (left (sweep P i.val)) (right (sweep P (i.val-1))) i (direction i.val)
    rw [move_left, move_right] at hs
    exact (ih (by omega)).trans hs

theorem alternating_compression (hq : 0 < q) (P : Rule q m) :
    Alternating (sweep P m) ∧ count (sweep P m) = count P ∧
    score P ≤ score (sweep P m) := by
  refine ⟨fun i => swept P m i i.isLt, sweep_mass hq P m, ?_⟩
  have hc := pipeline hq P (m+1) le_rfl
  rw [sweep, dif_neg (by omega : ¬ m < m)] at hc
  exact hc

end
end Shift
#print axioms Shift.alternating_compression
