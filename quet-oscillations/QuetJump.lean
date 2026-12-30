module

public import QuetRule

@[expose] public section

/-!
# Exact jumps for iterated sequence values

An implementation can descend through a tower of nested blocks. No
rounding of a large inverse is needed. The jump formula also makes sense
outside the block, where we use it only for polynomial interpolation.
-/

namespace Quet.Fast
open Finset

noncomputable def tower : ℕ → ℕ → ℕ
  | 0,n => n
  | j+1,n => tower j (a n)

/-- x i represents the (i+1)-fold iterate at the parent. Only the
coordinates i < k are used. -/
def jump (k t : ℕ) (x : ℕ → ℕ) : ℕ :=
  match k with
  | 0 => t
  | j+1 => ∑ i ∈ range t, jump j (x 0)
    (fun u => if _ : u < j then x (u+1) + jump (u+1) i x else 0)
termination_by k

def child (j i : ℕ) (x : ℕ → ℕ) (u : ℕ) :=
  if u < j then x (u+1) + jump (u+1) i x else 0

lemma jump_succ (j t : ℕ) (x : ℕ → ℕ) :
    jump (j+1) t x = ∑ i ∈ range t, jump j (x 0) (child j i x) := by
  rw [jump]
  simp
  rfl

lemma plateau_at {p : ℕ} (hp : 1 ≤ p) {t : ℕ} (ht : t < inc p) :
    inc (a p + t) = a p := by
  have hpos : 1 ≤ a p+t := (hp.trans (increasing.id_le p)).trans (Nat.le_add_right _ _)
  have lo := (greatest hpos).2 ⟨p,hp,rfl,by omega⟩
  obtain ⟨q,_,he,hl⟩ := (greatest hpos).1
  have hq : q < p+1 := by
    apply increasing.lt_iff_lt.mp
    rw [step hp]
    omega
  exact le_antisymm (he.symm ▸ increasing.monotone (show q ≤ p by omega)) lo

theorem jump_correct (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {t : ℕ} (ht : t ≤ inc n)
    (x : ℕ → ℕ) (hx : ∀ i < k, x i = tower (i+1) n) :
    tower k (a n + t) = tower (k+1) n + jump k t x := by
  induction k using Nat.strong_induction_on generalizing n t x with
  | ind k ih =>
    cases k with
    | zero => simp [tower,jump]
    | succ j =>
      rw [jump_succ]
      induction t with
      | zero => simp [tower]
      | succ t prev =>
        have hp : 1 ≤ a n+t := (hn.trans (increasing.id_le n)).trans (Nat.le_add_right _ _)
        have hm := plateau_at hn (show t < inc n by omega)
        have hchild (u : ℕ) (hu : u < j) :
            child j t x u = tower (u+1) (a n+t) := by
          rw [child,ite_eq_left hu,hx (u+1) (by omega)]
          exact (ih (u+1) (by omega) hn (by omega : t ≤ inc n) x
            (fun r hr => hx r (by omega))).symm
        have he := ih j (by omega) hp le_rfl (child j t x) hchild
        rw [hm] at he
        have h₀ : x 0 = a n := hx 0 (by omega)
        rw [← Nat.add_assoc, tower,step hp,hm,he,prev (by omega),sum_range_succ,Nat.add_assoc]
        rw [h₀]

theorem step_tower (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    tower (j+1) (n+1) = tower (j+1) n +
      jump j (inc n) (fun i => tower (i+1) n) := by
  rw [tower,step hn]
  exact jump_correct j hn le_rfl _ (fun _ _ => rfl)

end Quet.Fast
