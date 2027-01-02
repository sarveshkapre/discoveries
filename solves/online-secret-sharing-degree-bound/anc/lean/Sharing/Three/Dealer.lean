import Sharing.Three.Storage

/-! # Three primaries at ordinary dates and two planes with one scalar at a double
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable {z : Fin n → F} {s : ExtraKey F} {r : Tape F n}

def building (T : Family n) (v : Fin n) := (back T v).Nonempty ∧ ¬ Sink T v

theorem previous (m : building T v) (a : i ∈ prev (first T v)) : i < v :=
  (in_prev.mp a).2.trans_eq (advancing (show first T v ∈ back T v from selected m.1))

def entry (z : Fin n → F) (T : Family n) (r : Tape F n) (e : Edge n)
    (i : Fin n) (x : ExtraKey F) : ExtraKey F :=
  (rate T e i x.1 (spare T r i), vector z T e i x.2 (tilt T r i))

def inside (T : Family n) (r : Tape F n) (e : Edge n) : ExtraKey F :=
  (∑ p ∈ inner T e, mask r p, 0)

def core (z : Fin n → F) (T : Family n) (s : ExtraKey F) (r : Tape F n)
    (v : Fin n) : ExtraKey F :=
  if _m : building T v then s -
    (∑ i ∈ (prev (first T v)).attach, entry z T r (first T v) i (core z T s r i)) -
    inside T r (first T v)
  else r.1 v
termination_by v.val
decreasing_by exact previous _m i.property

def give (z : Fin n → F) (T : Family n) (s : ExtraKey F) (r : Tape F n)
    (e : Edge n) (i : Fin n) := entry z T r e i (core z T s r i)

def rest (z : Fin n → F) (T : Family n) (s : ExtraKey F) (r : Tape F n)
    (e : Edge n) : Plane F := s.2 - ∑ i ∈ prev e, (give z T s r e i).2

def dues (z : Fin n → F) (T : Family n) (s : ExtraKey F) (r : Tape F n) (v : Fin n) :=
  ∑ p ∈ outside T v, fee T v p (fun i ↦ (core z T s r i).1) (mask r)

def packet (z : Fin n → F) (T : Family n) (s : ExtraKey F) (r : Tape F n)
    (v : Fin n) : ExtraKey F × Plane F :=
  if Sink T v then ((s.1 - dues z T s r v, rest z T s r (first T v)),
    rest z T s r (second T v))
  else (core z T s r v, r.2.2 v)

abbrev Part (n : ℕ) := Unit ⊕ Bool ⊕ Bool ⊕ Fin n

def places (T : Family n) (v : Fin n) : Finset (Part n) :=
  disjSum univ (disjSum univ (disjSum (if Initial T v then ∅ else univ)
    (if Initial T v then Extra.partners v else ∅)))

def send (z : Fin n → F) (T : Family n) (s : ExtraKey F) (r : Tape F n)
    (v : Fin n) : Part n → F
  | .inl _ => (packet z T s r v).1.1
  | .inr (.inl false) => (packet z T s r v).1.2.1
  | .inr (.inl true) => (packet z T s r v).1.2.2
  | .inr (.inr (.inl false)) => (packet z T s r v).2.1
  | .inr (.inr (.inl true)) => (packet z T s r v).2.2
  | .inr (.inr (.inr j)) => book T r v j

def Silent (z : Fin n → F) (T : Family n) (s : ExtraKey F) (r : Tape F n) (I : Edge n) :=
  ∀ v ∈ I, ∀ p ∈ places T v, send z T s r v p = 0

theorem balance (a : building T v) : core z T s r v =
    s - (∑ i ∈ prev (first T v), give z T s r (first T v) i) - inside T r (first T v) := by
  rw [core,dif_pos a]
  exact congrArg (fun x ↦ s - x - inside T r (first T v))
    (sum_attach _ (give z T s r (first T v)))

end
end Three
