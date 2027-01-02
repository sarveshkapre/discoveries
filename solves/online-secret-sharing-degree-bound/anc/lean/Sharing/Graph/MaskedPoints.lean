import Sharing.Graph.Strategy
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! # From versioned labels to masked polynomial evaluations

The secret is the coefficient vector of a polynomial of degree below 2h.
A coalition gets an evaluation from any two distinct versions of one label.
If it sees only one version per label, translating each pad once keeps the
entire view unchanged, even if that version appears in many packets.
-/
namespace Frontier
open Arrival Network Polynomial Finset
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j q : ℕ} [Fact q.Prime]

abbrev Key (q h : ℕ) := Fin (2*h) → ZMod q
abbrev Pads (q : ℕ) := ZMod q → ZMod q

def poly (s : Key q h) := (degreeLTEquiv (ZMod q) (2*h)).symm s

def point (q : ℕ) (t : Ticket) : ZMod q := t.1
def tag (q : ℕ) (t : Ticket) : ZMod q := t.2.val

def value (s : Key q h) (r : Pads q) (t : Ticket) : ZMod q :=
  r (point q t) + tag q t * eval (point q t) (poly s).val

omit [Fact q.Prime] in
theorem points {t u : Ticket} (l : t.1 < q) (m : u.1 < q) :
    point q t = point q u ↔ t.1 = u.1 := by
  refine ⟨fun e ↦ ?_,fun e ↦ congrArg Nat.cast e⟩
  simpa only [point,ZMod.val_natCast_of_lt l,ZMod.val_natCast_of_lt m]
    using congrArg ZMod.val e

omit [Fact q.Prime] in
theorem tags {t u : Ticket} (big : 3 ≤ q) (ne : t.2 ≠ u.2) : tag q t ≠ tag q u := by
  intro eq
  apply ne
  apply Fin.ext
  simpa only [tag, ZMod.val_natCast_of_lt (t.2.isLt.trans_le big),
    ZMod.val_natCast_of_lt (u.2.isLt.trans_le big)] using congrArg ZMod.val eq

theorem read_point {s s' : Key q h} {r r' : Pads q} {t u : Ticket}
    (big : 3 ≤ q) (same : t.1 = u.1) (diff : t.2 ≠ u.2)
    (a : value s r t = value s' r' t) (b : value s r u = value s' r' u) :
    eval (point q t) (poly s).val = eval (point q t) (poly s').val := by
  have e : point q t = point q u := congrArg Nat.cast same
  unfold value at a b
  rw [←e] at b
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (tag q t - tag q u) *
    (eval (point q t) (poly s).val - eval (point q t) (poly s').val) = 0 by
      linear_combination a - b)).resolve_left
  exact sub_ne_zero.mpr (tags big diff)

theorem recover (z : Labels E P k h) (pos : 0 < h) (big : 3 ≤ q)
    (bound : k * width h ≤ q) (ij : i < j) (hj : j < k) (e : E i j)
    {s s' : Key q h} {r r' : Pads q}
    (a : ∀ t ∈ P i, value s r t = value s' r' t)
    (b : ∀ t ∈ P j, value s r t = value s' r' t) : s = s' := by
  have hi := ij.trans hj
  let A := hits (P i) (P j)
  have old (t : A) := (mem_filter.mp t.property).1
  have small (t : A) := (z.bound _ hi _ (old t)).trans_le bound
  have inj : Function.Injective (fun t : A ↦ point q t.val) := by
    intro t u f
    exact Subtype.ext (z.simple _ hi (old t) (old u) ((points (small t) (small u)).mp f))
  have lt (p : Key q h) : (poly p).val.natDegree < Fintype.card A := by
    rw [Fintype.card_coe]
    apply lt_of_lt_of_le _ (z.enough i j ij hj e)
    by_cases a : (poly p).val = 0
    · rw [a,natDegree_zero]; omega
    exact (natDegree_lt_iff_degree_lt a).mpr (mem_degreeLT.mp (poly p).property)
  apply (degreeLTEquiv (ZMod q) (2*h)).symm.injective
  apply Subtype.ext
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ inj ?_ (max_lt (lt s) (lt s'))
  intro t
  obtain ⟨ht,u,hu,eq,ne⟩ := mem_filter.mp t.property
  exact read_point big eq ne (a _ ht) (b _ hu)

theorem hide (z : Labels E P k h) (bound : k * width h ≤ q)
    {S : Team} (sub : S ⊆ range k) (no : ¬wins E S) (s s' : Key q h) :
    ∃ d : Pads q, ∀ r i, i ∈ S → ∀ t ∈ P i, value s r t = value s' (r+d) t := by
  let seen (p : ZMod q) (t : Ticket) := ∃ i ∈ S, t ∈ P i ∧ point q t = p
  let v (p : ZMod q) := if a : ∃ t, seen p t then tag q a.choose else 0
  refine ⟨fun p ↦ v p * (eval p (poly s).val - eval p (poly s').val), ?_⟩
  intro r i hi t ht
  have a : ∃ u, seen (point q t) u := ⟨t,i,hi,ht,rfl⟩
  have same : v (point q t) = tag q t := by
    dsimp [v]
    rw [dif_pos a]
    obtain ⟨j,hj,hu,e⟩ := a.choose_spec
    have ik := mem_range.mp (sub hi)
    have jk := mem_range.mp (sub hj)
    have eq := (points ((z.bound _ jk _ hu).trans_le bound)
      ((z.bound _ ik _ ht).trans_le bound)).mp e
    have same : a.choose.2 = t.2 := by
      by_contra ne
      exact no ⟨j,hj,i,hi,z.safe _ jk _ ik _ hu _ ht eq ne⟩
    simp only [tag,same]
  simp only [value,Pi.add_apply,same]
  ring

end
end Frontier
