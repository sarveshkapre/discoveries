import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Cutting a match into rooted pieces

A label in a host consists of one of the two initial vertices followed
by a list of child ranks. Keep only edges directed away from the seed
in every host. At a given depth of the first host the pieces have at
most two starting points per host.

The proof charges each start to a vertex of minimal depth in another
orientation, inside its own first-host descendants. No bound on the
height of the ambient trees enters the count.
-/

noncomputable section
open Finset Relation
namespace PA.Growth

abbrev Label := Fin 2 × List ℕ

/-- One step down an ordered address. -/
def Child (u v : Label) : Prop := u.1 = v.1 ∧ ∃ j, v.2 = u.2 ++ [j]

/-- A finite connected match, with the same abstract edges embedded in
each host. An unoriented seed edge can join the two empty addresses. -/
structure Layout (k n : ℕ) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v}, adj u v → adj v u
  connected : ∀ S : Fin n → Prop, (∃ u, S u) →
    (∀ u v, S u → adj u v → S v) → ∀ v, S v
  label : Fin k → Fin n → Label
  inj : ∀ i, Function.Injective (label i)
  edge : ∀ i u v, adj u v → Child (label i u) (label i v) ∨
    Child (label i v) (label i u) ∨ ((label i u).2 = [] ∧ (label i v).2 = [])

namespace Layout
variable {k n : ℕ} (M : Layout k n) {i : Fin k} {x y u v : Fin n}

def down (i : Fin k) (u v : Fin n) : Prop := Child (M.label i u) (M.label i v)

def depth (i : Fin k) (u : Fin n) : ℕ := (M.label i u).2.length

def below (i : Fin k) (x u : Fin n) : Prop :=
  (M.label i x).1 = (M.label i u).1 ∧ (M.label i x).2 <+: (M.label i u).2

def peak (i : Fin k) (x : Fin n) : Prop := ¬ ∃ u, M.adj u x ∧ M.down i u x

def aligned (u v : Fin n) : Prop := M.adj u v ∧ ∀ i, M.down i u v

def start (v : Fin n) : Prop := ¬ ∃ u, M.aligned u v

theorem self_below (i : Fin k) (x : Fin n) : M.below i x x :=
  ⟨rfl, ⟨[], List.append_nil _⟩⟩

theorem step (h : M.down i u v) : M.depth i v = M.depth i u + 1 := by
  obtain ⟨_, j, he⟩ := h
  simp [depth, he]

theorem child_below (h : M.down i u v) : M.below i u v := by
  obtain ⟨hs, j, he⟩ := h
  exact ⟨hs, [j], he.symm⟩

theorem compare (a : M.below i x u) (b : M.below i y u)
    (c : M.depth i x ≤ M.depth i y) : M.below i x y := by
  refine ⟨a.1.trans b.1.symm, ?_⟩
  rcases List.prefix_or_prefix_of_prefix a.2 b.2 with h | h
  · exact h
  · rw [h.eq_of_length_le c]

theorem unique (a : M.below i x u) (b : M.below i y u)
    (c : M.depth i x = M.depth i y) : x = y := by
  have h := M.compare a b c.le
  exact M.inj i (Prod.ext h.1 (h.2.eq_of_length_le c.ge))

/-- The only way out of the cone below x, when x is not a seed, is
through the parent of x itself. -/
theorem exit (hx : 0 < M.depth i x) (a : M.below i x u) (h : M.adj u v)
    (b : ¬ M.below i x v) : u = x ∧ M.down i v x := by
  have le : M.depth i x ≤ M.depth i u := a.2.length_le
  rcases M.edge i u v h with e | e | e
  · have t := M.child_below (i := i) (u := u) (v := v) e
    exact (b ⟨a.1.trans t.1, a.2.trans t.2⟩).elim
  · have t := M.child_below (i := i) (u := v) (v := u) e
    have l := M.step (i := i) (u := v) (v := u) e
    have lt : M.depth i v < M.depth i x := lt_of_not_ge fun ge => b (M.compare a t ge)
    have hu := M.unique (M.self_below i u) a (by omega)
    exact ⟨hu, hu ▸ (show M.down i v u from e)⟩
  · have z : M.depth i u = 0 := List.length_eq_zero_iff.mpr e.1
    omega

theorem above (h : M.peak i x) (hx : 0 < M.depth i x) (y : Fin n) :
    M.below i x y := by
  refine M.connected (M.below i x) ⟨x, M.self_below i x⟩ ?_ y
  intro u v a e
  by_contra b
  obtain ⟨rfl, hv⟩ := M.exit hx a e b
  exact h ⟨v, M.symm e, hv⟩

theorem peak_unique (hx : M.peak i x) (hy : M.peak i y)
    (s : (M.label i x).1 = (M.label i y).1) : x = y := by
  have aux (u v : Fin n) (p : M.peak i u)
      (e : (M.label i u).1 = (M.label i v).1) : M.below i u v := by
    by_cases h : M.depth i u = 0
    · refine ⟨e, ?_⟩
      rw [List.length_eq_zero_iff.mp h]
      exact ⟨_, List.nil_append _⟩
    · exact M.above p (Nat.pos_of_ne_zero h) _
  have a := aux x y hx s
  exact M.inj i (Prod.ext s (a.2.eq_of_length_le (aux y x hy s.symm).2.length_le))

/-- Every start encloses a peak from at least one of the orientations.
Follow the disagreeing host upward. The boundary edge cannot be used
to leave the cone. -/
theorem peak_below (j : Fin k) (a : M.start x) :
    ∃ i v, M.peak i v ∧ M.below j x v := by
  classical
  by_cases p : M.peak j x
  · exact ⟨j, x, p, M.self_below j x⟩
  obtain ⟨u, e, d⟩ := not_not.mp p
  have disagree : ¬ ∀ i, M.down i u x := fun h => a ⟨u, e, h⟩
  obtain ⟨i, hd⟩ := not_forall.mp disagree
  let S := univ.filter (M.below j x)
  obtain ⟨v, hv, l⟩ := S.exists_min_image (M.depth i)
    ⟨x, mem_filter.mpr ⟨mem_univ _, M.self_below _ _⟩⟩
  have h := (mem_filter.mp hv).2
  refine ⟨i, v, ?_, h⟩
  rintro ⟨w, ew, dw⟩
  have out : ¬ M.below j x w := by
    intro b
    have hw := l w (mem_filter.mpr ⟨mem_univ _, b⟩)
    have t := M.step dw
    omega
  have pos : 0 < M.depth j x := by rw [M.step d]; omega
  obtain ⟨rfl, c⟩ := M.exit pos h (M.symm ew) out
  have heq := M.unique (M.child_below c) (M.child_below d)
    (by have := M.step c; have := M.step d; omega)
  exact hd (heq ▸ dw)

open Classical in
def starts : Finset (Fin n) := univ.filter M.start

open Classical in
def piece (x : Fin n) : Finset (Fin n) :=
  univ.filter (ReflTransGen M.aligned x)

theorem mem_starts : x ∈ M.starts ↔ M.start x := by classical simp [starts]

theorem mem_piece : v ∈ M.piece x ↔ ReflTransGen M.aligned x v := by
  classical simp [piece]

/-- Two starts at the same depth have disjoint cones. Their charged
peaks cannot coincide, even when a matched path uses a seed edge. -/
theorem count (j : Fin k) (d : ℕ) :
    #{x ∈ M.starts | M.depth j x = d} ≤ 2 * k := by
  classical
  choose host vertex cert using fun x : M.starts =>
    M.peak_below j (M.mem_starts.mp x.property)
  let f := fun x : M.starts => (host x, (M.label (host x) (vertex x)).1)
  let F := fun x : Fin n => if h : x ∈ M.starts then f ⟨x, h⟩ else (j, 0)
  let S := {x ∈ M.starts | M.depth j x = d}
  have inj : Set.InjOn F S := by
    intro x hx y hy e
    obtain ⟨a, ax⟩ := mem_filter.mp hx
    obtain ⟨b, by'⟩ := mem_filter.mp hy
    let u : M.starts := ⟨x, a⟩
    let v : M.starts := ⟨y, b⟩
    have eq : f u = f v := by simpa only [F, dif_pos a, dif_pos b] using e
    have he : host u = host v := congrArg Prod.fst eq
    have hs : (M.label (host u) (vertex u)).1 = (M.label (host v) (vertex v)).1 :=
      congrArg Prod.snd eq
    rw [he] at hs
    have hp : M.peak (host v) (vertex u) := he ▸ (cert u).1
    have vu := M.peak_unique hp (cert v).1 hs
    have l := (cert u).2
    rw [vu] at l
    exact M.unique l (cert v).2 (ax.trans by'.symm)
  have h := card_le_card_of_injOn (s := S) (t := univ) F (fun _ _ => mem_univ _) inj
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm k] using h

theorem covered (j : Fin k) (v : Fin n) :
    ∃ x ∈ M.starts, v ∈ M.piece x := by
  suffices h : ∀ d w, M.depth j w = d → ∃ x ∈ M.starts, w ∈ M.piece x from h _ v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w hw
    by_cases p : M.start w
    · exact ⟨w, M.mem_starts.mpr p, M.mem_piece.mpr .refl⟩
    obtain ⟨u, e⟩ := not_not.mp p
    have l := M.step (e.2 j)
    obtain ⟨x, hx, b⟩ := ih (M.depth j u) (by omega) u rfl
    exact ⟨x, hx, M.mem_piece.mpr ((M.mem_piece.mp b).tail e)⟩

/-- A kept path stays below its start in every coordinate. -/
theorem piece_below (i : Fin k) (h : v ∈ M.piece x) : M.below i x v := by
  have t := M.mem_piece.mp h
  clear h
  induction t with
  | refl => exact M.self_below _ _
  | tail _ e ih =>
    have b := M.child_below (e.2 i)
    exact ⟨ih.1.trans b.1, ih.2.trans b.2⟩

theorem cover (j : Fin k) : n ≤ ∑ x ∈ M.starts, (M.piece x).card := by
  have h : (univ : Finset (Fin n)) ⊆ M.starts.biUnion M.piece :=
    fun v _ => mem_biUnion.mpr (M.covered j v)
  simpa using (card_le_card h).trans card_biUnion_le

/-- Sum the cost of the pieces. The weight w can absorb the common
normalization in a moment estimate. -/
theorem bound (j : Fin k) {w : ℝ} (hw : 0 ≤ w) {V : ℕ → ℝ}
    (pos : ∀ d, 0 ≤ V d) (cost : ∀ x ∈ M.starts,
      ((M.piece x).card : ℝ) * w ≤ V (M.depth j x)) :
    ∃ m, (n : ℝ) * w ≤ 2 * (k : ℝ) * ∑ d ∈ range m, V d := by
  obtain ⟨m, hm⟩ := exists_nat_subset_range (M.starts.image (M.depth j))
  have dom : ∀ x ∈ M.starts, M.depth j x ∈ range m :=
    fun _ hx => hm (mem_image_of_mem _ hx)
  refine ⟨m, ?_⟩
  calc
    _ ≤ (↑(∑ x ∈ M.starts, (M.piece x).card) : ℝ) * w :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (M.cover j)) hw
    _ ≤ ∑ x ∈ M.starts, V (M.depth j x) := by
      rw [Nat.cast_sum, sum_mul]
      exact sum_le_sum cost
    _ = ∑ d ∈ range m, ∑ x ∈ M.starts with M.depth j x = d, V (M.depth j x) :=
      (sum_fiberwise_of_maps_to dom _).symm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro d _
      have h : (↑(#{x ∈ M.starts | M.depth j x = d}) : ℝ) ≤ 2 * k := by
        exact_mod_cast M.count j d
      trans ∑ _x ∈ M.starts with M.depth j _x = d, V d
      · exact sum_le_sum fun x hx => le_of_eq (congrArg V (mem_filter.mp hx).2)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h (pos d)

end Layout
end PA.Growth
