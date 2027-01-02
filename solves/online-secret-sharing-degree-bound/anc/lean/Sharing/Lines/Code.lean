import Sharing.Lines.Projection
import Sharing.Model.Reserves

/-! # The ordinary line copies

At arrival u, store a value on each affine line and one reserve per
possible future group. Completing a group gives two symbols: its residual
value at the new arrival and the residual slope. If there is a completion,
its first residual value supplies the reusable value at no further cost.
-/
namespace Ordinary
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n} {e f p : Edge n} {u v w t : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}

abbrev Line (F : Type) (h : ℕ) := Fin h → F
abbrev Key (F : Type) (h : ℕ) := Line F h × Line F h
abbrev Seed (F : Type) (n d h : ℕ) :=
  (Fin n → Line F h) × (Fin n → Fin (d+1) → Line F h)
abbrev At (n h : ℕ) := Edge n × Bool × Fin h
abbrev Part (n h : ℕ) :=
  (Fin h) ⊕ (ℕ × Fin h) ⊕ At n h

def proj (z : Fin n → F) (s : Key F h) (v : Fin n) (l : Fin h) :=
  s.1 l + z v * s.2 l
def ticket (T : Family n) (r : Seed F n d h) (u : Fin n) (e : Edge n) (l : Fin h) :=
  r.2 u (cut d (idx T u e)) l
def leftSum (T : Family n) (r : Seed F n d h) (e : Edge n) (l : Fin h) :=
  ∑ u ∈ prev e, ticket T r u e l
def anchor (z : Fin n → F) (T : Family n) (s : Key F h) (r : Seed F n d h)
    (v : Fin n) (l : Fin h) :=
  proj z s v l - if (back T v).Nonempty then leftSum T r (first T v) l else r.1 v l
def rightSum (z : Fin n → F) (T : Family n) (s : Key F h) (r : Seed F n d h)
    (e : Edge n) (l : Fin h) :=
  ∑ u ∈ prev e, (ticket T r u e l - anchor z T s r u l) / (z (last e) - z u)
def output (z : Fin n → F) (T : Family n) (s : Key F h) (r : Seed F n d h)
    (e : Edge n) (t : Bool) (l : Fin h) :=
  if t then s.2 l - rightSum z T s r e l else proj z s (last e) l - leftSum T r e l

def positions (T : Family n) (v : Fin n) (d h : ℕ) : Finset (Part n h) :=
  disjSum (if (back T v).Nonempty then ∅ else univ)
    (disjSum (range (d - #(back T v)) ×ˢ univ) (back T v ×ˢ univ ×ˢ univ))

def symbol (z : Fin n → F) (T : Family n) (v : Fin n) (s : Key F h) (r : Seed F n d h) :
    Part n h → F
  | .inl l => proj z s v l - r.1 v l
  | .inr (.inl (j,l)) => r.2 v (cut d j) l
  | .inr (.inr (e,t,l)) => output z T s r e t l

def Same (z : Fin n → F) (T : Family n) (I : Edge n) (s s' : Key F h)
    (r r' : Seed F n d h) :=
  ∀ v ∈ I, ∀ x ∈ positions T v d h, symbol z T v s r x = symbol z T v s' r' x

theorem known (T : Family n) (v : Fin n) (d h : ℕ) :
    positions (past T v) v d h = positions T v d h := by
  simp only [positions,seen T (le_refl v)]

theorem known_left (T : Family n) (r : Seed F n d h) (k : last e ≤ v)
    (l : Fin h) : leftSum (past T v) r e l = leftSum T r e l := by
  simp only [leftSum,ticket,history_idx T k]

theorem known_anchor (z : Fin n → F) (T : Family n) (s : Key F h) (r : Seed F n d h)
    (k : u ≤ v) (l : Fin h) : anchor z (past T v) s r u l = anchor z T s r u l := by
  have a : first (past T v) u = first T u := by simp only [first,seen T k]
  simp only [anchor,a,seen T k]
  split
  · next q =>
    have he : first T u ∈ back T u := selected q
    rw [known_left _ _ ((in_back.mp he).2.le.trans k)]
  · rfl

theorem history (z : Fin n → F) (T : Family n) (v : Fin n) (s : Key F h)
    (r : Seed F n d h) (x : Part n h) (hx : x ∈ positions T v d h) :
    symbol z (past T v) v s r x = symbol z T v s r x := by
  rcases x with l|⟨j,l⟩|⟨e,i,l⟩
  · rfl
  · rfl
  · simp only [positions,inr_mem_disjSum] at hx
    have a := (in_back.mp ((mem_product.mp hx).1)).2
    have b : rightSum z (past T v) s r e l = rightSum z T s r e l := by
      apply sum_congr rfl
      intro u hu
      rw [known_anchor _ _ _ _ ((in_prev.mp hu).2.le.trans a.le)]
      simp only [ticket,history_idx T a.le]
    simp only [symbol,output,known_left _ _ a.le,b]

end
end Ordinary
