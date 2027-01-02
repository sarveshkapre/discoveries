import Sharing.Grid.Projection
import Sharing.Grid.PairDrop
import Sharing.Grid.Windows

/-! # One matching decreases the sum of the conditional entropies
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)
variable {i l : Fin r} {t : ZMod h} {D : FiniteScheme (Fin n)}

variable {a b : Address k h} {A B C : Finset (Address k h)}

def prior (i l : Fin r) (a : Address k h) (C : Finset (Address k h)) :=
  background e i l (C.erase a)

/-- The target direction is the only one that meets the proposed left set. -/
theorem alone (il : i ≠ l) (t0 : (l.val:ZMod h) - (i.val:ZMod h) = t)
    (only : ∀ j : Direction k, b - shift j t ∈ A → b - shift j t = a) :
    ¬wins (grid e) (insert (e (l,b)) (prior e i l a A)) := by
  rw [prior,paired e il,t0]
  rintro ⟨j,m⟩
  exact (mem_erase.mp m).1 (only j (mem_erase.mp m).2)

theorem step (ok : D.perfect (wins (grid e))) (il : i ≠ l)
    (t0 : (l.val:ZMod h) - (i.val:ZMod h) = t)
    (j : Direction k) (meet : b - shift j t = a)
    (unique : ∀ s : Direction k, b - shift s t ∈ A → b - shift s t = a)
    (aux : witness t b ∈ B) (skip : a ∉ B)
    (u : A ⊆ C) (v : B ⊆ C) (ha : a ∈ C) :
    residual D (e (i,a)) (prior e i l a C) + residual D (e (l,b)) (background e i l C) +
      D.secretEntropy ≤ residual D (e (i,a)) (prior e i l a A) +
        residual D (e (l,b)) (background e i l B) := by
  have join := together e il b (A.erase a) j
  have spare := together e il b (A.erase a) (some none)
  rw [t0,meet] at join
  rw [t0] at spare
  have low : A.erase a ⊆ C.erase a := erase_subset_erase a u
  have high : B ⊆ C.erase a := by
    intro z m
    exact mem_erase.mpr ⟨fun he ↦ skip (he ▸ m),v m⟩
  exact pay ok (alone e il t0 unique) join spare ((left e il).mpr aux)
    (union_subset (grow e low) (grow e high))
    (insert_subset ((left e il).mpr ha)
      (union_subset (grow e ((erase_subset _ _).trans u)) (grow e v)))

theorem first_step (ok : D.perfect (wins (grid e))) (il : i ≠ l)
    (t0 : (l.val:ZMod h) - (i.val:ZMod h) = t) (nz : t ≠ 0) (a : Address k h) :
    residual D (e (i,a)) (prior e i l a (window t 0 a)) +
      residual D (e (l,a)) (background e i l (window t 0 a)) + D.secretEntropy ≤
      D.shareEntropy (e (i,a)) + D.shareEntropy (e (l,a)) := by
  have z : a ≠ witness t a := by
    intro g
    have m : a.2 = a.2 - t := congrArg Prod.snd g
    exact nz (sub_eq_self.mp m.symm)
  refine (step e ok il t0 (a:=a) (b:=a) (A:=∅) (B:={witness t a}) none
    (by simp [shift]) (by simp) (mem_singleton_self _) (fun m ↦ z (mem_singleton.mp m)) (empty_subset _)
    (singleton_subset_iff.mpr (witness_mem t a 0)) (here t a _)).trans ?_
  exact add_le_add (D.increment_cap _ _) (D.increment_cap _ _)

theorem later_step (ok : D.perfect (wins (grid e))) (il : i ≠ l)
    (t0 : (l.val:ZMod h) - (i.val:ZMod h) = t) (nz : t ≠ 0)
    (a : Address k h) (j : Fin k) :
    let b := advance t j a
    residual D (e (i,a)) (prior e i l a (window t (j.val+1) a)) +
      residual D (e (l,b)) (background e i l (window t (j.val+1) b)) + D.secretEntropy ≤
      residual D (e (i,a)) (prior e i l a (window t j.val a)) +
      residual D (e (l,b)) (background e i l (window t j.val b)) := by
  dsimp only
  rw [next_eq]
  exact step e ok il t0 (some (some j)) (add_sub_cancel_right _ _)
    (crossing t a j nz) (witness_mem _ _ _) (across t a j nz)
    (nested t a j) ((nested t _ j).trans (next_eq t a j).subset) (here t a _)

end
end Layered
