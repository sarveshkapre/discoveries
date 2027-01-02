import Sharing.Three.Scalars
import Sharing.Three.Rays

/-! # Where each scalar is stored
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

abbrev ExtraKey (F : Type) := F × Plane F
abbrev Tape (F : Type) (n : ℕ) :=
  (Fin n → ExtraKey F) × (Fin n → Fin n → F) × (Fin n → Plane F)

def book (T : Family n) (r : Tape F n) (i j : Fin n) :=
  if j < i ∧ ¬ FirstPair T {i,j} then r.2.1 j i else r.2.1 i j

/-- The two endpoints use different halves of a slot only for an opening pair. -/
def mask (r : Tape F n) (p : Edge n) :=
  if h : ∃ i j, i < j ∧ p = {i,j} then r.2.1 h.choose h.choose_spec.choose else 0

omit [NeZero n] in
theorem sorted (r : Tape F n) (l : i < j) : mask r {i,j} = r.2.1 i j := by
  have m : ∃ a b, a < b ∧ ({i,j} : Edge n) = {a,b} := ⟨i,j,l,rfl⟩
  rw [mask,dif_pos m]
  obtain ⟨t,q⟩ := m.choose_spec.choose_spec
  have e : i = m.choose ∨ i = m.choose_spec.choose :=
    by simpa using q.subset (show i ∈ ({i,j} : Edge n) by simp)
  have f : j = m.choose ∨ j = m.choose_spec.choose :=
    by simpa using q.subset (show j ∈ ({i,j} : Edge n) by simp)
  have a : m.choose = i := by omega
  have b : m.choose_spec.choose = j := by omega
  rw [b,a]

theorem same_mask (r : Tape F n) (ne : i ≠ j) (u : ¬FirstPair T {i,j}) :
    book T r i j = mask r {i,j} := by
  rcases lt_or_gt_of_ne ne with l|l
  · rw [sorted r l,book,if_neg (fun c ↦ l.not_gt c.1)]
  rw [book,if_pos ⟨l,u⟩,Finset.pair_comm,sorted r l]

def tilt (T : Family n) (r : Tape F n) (i : Fin n) :=
  if Initial T i then
    if Mated T i then book T r i (mate T i) else book T r i (clock T)
  else (r.2.2 i).2

def spare (T : Family n) (r : Tape F n) (i : Fin n) :=
  if Initial T i then book T r i (clock T) else (r.2.2 i).1

/-- Independent changes requested by the plane and scalar proofs. -/
def realize (T : Family n) (u : Fin n → Plane F) (l a b : Fin n → F)
    (q : Edge n → F) : Tape F n := (fun i ↦ (a i,u i),
    fun i j ↦ if FirstPair T {i,j} then l i else
      if j = clock T then (if Mated T i then b i else l i) else q {i,j},
    fun i ↦ (b i,l i))

variable (u : Fin n → Plane F) (l a b : Fin n → F) (q : Edge n → F)

theorem both_initial (y : Initial T i) (z : Initial T j)
    (m : ¬ Initial T v) (ne : i ≠ j) (k : ¬FirstPair T {i,j}) :
    mask (realize T u l a b q) {i,j} = q {i,j} := by
  rw [←same_mask (T:=T) _ ne k]
  unfold book
  split
  · simp only [realize,if_neg k,if_neg (later_clock y m).ne,Finset.pair_comm j i]
  simp only [realize,if_neg k,if_neg (later_clock z m).ne]

end
end Three
