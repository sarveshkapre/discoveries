import Ranked.Parents

/-!
# A specified insertion history

If every particle visits its proposed address, it stops there. Its
parent is already present and all proposed addresses are distinct.
This gives disjoint events even when labels of siblings are forgotten.
-/

noncomputable section
open Finset
namespace Ranked

theorem arrive_empty {f : Ray} {S : Finset Address} (h : [] ∉ S) :
    arrive S f = [] := by
  have e : stop S f ≤ 0 := Nat.find_min' _ (show prefixAt f 0 ∉ S by simpa [prefixAt])
  rw [arrive, Nat.eq_zero_of_le_zero e]
  simp [prefixAt]

theorem arrive_after {f : Ray} {S : Finset Address} {u : Address} {j : ℕ}
    (closed : ClosedUp S) (prev : u ∈ S) (fresh : u++[j] ∉ S)
    (h : visits f (u++[j])) : arrive S f = u++[j] := by
  have e : stop S f ≤ (u++[j]).length :=
    Nat.find_min' _ (by rw [show prefixAt f (u++[j]).length = u++[j] from h]; exact fresh)
  have g : (u++[j]).length ≤ stop S f := by
    by_contra! lt
    simp only [List.length_append, List.length_cons, List.length_nil] at lt
    have v := earlier f (show stop S f ≤ u.length by omega)
    rw [show prefixAt f u.length = u from visits_of_prefix h (List.prefix_append _ _)] at v
    exact new_site S f (closed v prev)
  rw [arrive, le_antisymm e g]
  exact h

namespace Parents
variable {n : ℕ} {p q : Parents n} {a : Label p} {b : Label q} {f : ℕ → Ray}

def Trace (p : Parents n) (a : Label p) (f : ℕ → Ray) :=
  ∀ i : Vertex n, visits (f i.val) (address p a i)

theorem located (h : Trace p a f) (t : ℕ) (ht : t ≤ n+1) :
    ∀ v : Vertex n, address p a v ∈ tree f t ↔ v.val < t := by
  induction t with
  | zero => simp [tree]
  | succ t ih =>
    have e := ih (by omega)
    let u : Vertex n := ⟨t, by omega⟩
    have stop_at (x : Vertex n) (hx : x.val = t) : arrive (tree f t) (f t) = address p a x := by
      have g : address p a x ∉ tree f t := by
        rw [e, hx]
        exact lt_irrefl _
      have k := h x
      rw [hx] at k
      induction x using Fin.cases with
      | zero =>
        rw [address_zero] at g ⊢
        exact arrive_empty g
      | succ i =>
        rw [address_succ] at g k ⊢
        exact arrive_after (tree_closed _ _) ((e _).mpr (hx ▸ prev_lt p i)) g k
    intro v
    rw [tree, mem_insert, stop_at u rfl, (address_inj p a).eq_iff, e]
    rw [Fin.ext_iff]
    change v.val = t ∨ v.val < t ↔ v.val < t+1
    omega

theorem position (h : Trace p a f) (x : Vertex n) :
    address p a x = arrive (tree f x.val) (f x.val) := by
  have e := (located h (x.val+1) (by omega) x).mpr (Nat.lt_succ_self _)
  rw [tree, mem_insert] at e
  exact e.resolve_right fun v => (lt_irrefl _) ((located h x.val (by omega) x).mp v)

theorem same_parents (h : Trace p a f) (k : Trace q b f) : p = q := by
  have same (i : Vertex n) : address p a i = address q b i :=
    (position h i).trans (position k i).symm
  funext i
  have e := same i.succ
  rw [address_succ, address_succ, ← same] at e
  have g := address_inj p a (strip_last e).1
  have eq : (prev p i).val = (prev q i).val := congrArg Fin.val g
  exact Fin.ext eq

theorem same_labels (h : Trace p a f) {b : Label p} (k : Trace p b f) : a = b := by
  funext v
  apply Function.Embedding.ext
  intro j
  have e := (position h j.val.succ).trans (position k j.val.succ).symm
  rw [address_succ, address_succ, rank_kid p a j, rank_kid p b j] at e
  exact (strip_last e).2

/-- At the final time the proposed positions cover the tree. -/
theorem onto (h : Trace p a f) :
    (univ.image (address p a)) = tree f (n+1) := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact (located h _ le_rfl i).mpr i.isLt
  · rw [tree_size, card_image_of_injective _ (address_inj p a), card_univ, Fintype.card_fin]

end Parents
end Ranked
