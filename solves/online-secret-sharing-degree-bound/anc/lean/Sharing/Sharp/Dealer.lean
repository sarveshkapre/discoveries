import Sharing.Sharp.Tape
import Sharing.Scalar.Code

/-! # The two-coordinate dealer
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable {s : Plane F} {r : Seeds F n} {z : Fin n → F}

def bonus (z : Fin n → F) (T : Family n) (r : Seeds F n) (e : Edge n) (i : Fin n) :=
  if Uses T i e then slot T r i (mark T (last e)) • ray (z i) else 0

def base (z : Fin n → F) (T : Family n) (s : Plane F) (r : Seeds F n) (v : Fin n) :=
  if _a : Links T v then s -
    ∑ i ∈ (prev (first T v)).attach, (base z T s r i.val + bonus z T r (first T v) i)
  else r.1 v
termination_by v.val
decreasing_by exact Extra.earlier _a i.property

def residual (z : Fin n → F) (T : Family n) (s : Plane F) (r : Seeds F n) (e : Edge n) :=
  s - (∑ i ∈ prev e, (base z T s r i + bonus z T r e i)) - interior T r e

def projected (z : Fin n → F) (T : Family n) (s : Plane F) (r : Seeds F n) (e : Edge n) :=
  along (slope T e F) (residual z T s r e)

def joint (z : Fin n → F) (T : Family n) (s : Plane F) (r : Seeds F n) (v : Fin n) :=
  s.1 - (∑ i ∈ common T v, (base z T s r i).1) - outer T r v

/-- The first two positions hold a primary, a residual, or the two projections.
A patch uses only the first of the two positions. -/
def pair (z : Fin n → F) (T : Family n) (s : Plane F) (r : Seeds F n) (v : Fin n) : Plane F :=
  if Live T v then base z T s r v
  else if Thin T v then
    (projected z T s r (first T v),if Sink T v then projected z T s r (second T v) else 0)
  else if (back T v).Nonempty then residual z T s r (first T v) else 0

abbrev Part (n : ℕ) := Bool ⊕ Unit ⊕ Fin n

def places (T : Family n) (v : Fin n) : Finset (Part n) :=
  disjSum univ (disjSum (if Thin T v then univ else ∅)
      (if Live T v then Extra.partners v else ∅))

def send (z : Fin n → F) (T : Family n) (s : Plane F) (r : Seeds F n)
    (v : Fin n) : Part n → F
  | .inl false => (pair z T s r v).1
  | .inl true => (pair z T s r v).2
  | .inr (.inl _) => joint z T s r v
  | .inr (.inr j) => slot T r v j

def Silent (z : Fin n → F) (T : Family n) (s : Plane F) (r : Seeds F n) (I : Edge n) :=
  ∀ v ∈ I, ∀ p ∈ places T v, send z T s r v p = 0

theorem Thin.inactive (a : Thin T v) : ¬Live T v := by
  intro l
  rcases a with b|b
  · exact l.nonsink b
  exact b.1.1 l.1

theorem Live.links (a : Live T v) (m : e ∈ back T v) : Links T v :=
  ⟨by have b := a.2; have y := card_pos.mpr ⟨e,m⟩; omega, a.1⟩

theorem plain (h : Valid T 2) (a : ¬Thin T v) (u : e ∈ back T v) :
    e = first T v := by
  have c := back_size h v
  have d : #(back T v) ≠ 2 := fun q ↦ a (.inl q)
  have y := card_pos.mpr ⟨e,u⟩
  have k : #(back T v) = 1 := by omega
  obtain ⟨f,eq⟩ := card_eq_one.mp k
  exact (mem_singleton.mp (eq ▸ u : e ∈ ({f} : Family n))).trans
    (mem_singleton.mp (eq ▸ selected ⟨e,u⟩ : first T v ∈ ({f} : Family n))).symm

theorem first_sum (a : Links T v) :
    base z T s r v = s - ∑ i ∈ prev (first T v),
      (base z T s r i + bonus z T r (first T v) i) := by
  rw [base,dif_pos a]
  exact congrArg (s - ·) (sum_attach _ (fun i ↦ base z T s r i + bonus z T r (first T v) i))

theorem plain_interior (a : ¬Thin T (last e)) : interior T r e = 0 := by simp [interior,internal,a]

end
end Incidence
