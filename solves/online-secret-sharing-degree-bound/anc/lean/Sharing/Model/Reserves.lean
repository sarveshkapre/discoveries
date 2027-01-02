import Sharing.Model.Families

/-! # Reserve allocation

At an old member u, different subsequently completed sets consume consecutive
ordinary reserves. The ordering only uses the completed prefix. The
clipping function at the end gives a fixed type to seed addresses.
-/
namespace Hyper
open Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n} {e f p : Edge n} {u v w t : Fin n}

section Rank
variable {A B : Type} [LinearOrder B] (k : A → B) (U : Finset A) {x y : A}
def position (x : A) := #(U.filter fun y ↦ k y < k x)
theorem position_lt (hx : x ∈ U) : position k U x < #U := by
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h ↦ ?_⟩
  exact (lt_irrefl _ (mem_filter.mp (h hx)).2)
theorem position_lt_of_lt (hx : x ∈ U) (l : k x < k y) :
    position k U x < position k U y := by
  apply card_lt_card
  refine ⟨?_,fun h ↦ ?_⟩
  · intro a ha
    obtain ⟨m,z⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨m,z.trans l⟩
  · exact (lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hx,l⟩))).2)
theorem position_inj (ki : Function.Injective k) (hx : x ∈ U) (hy : y ∈ U)
    (eq : position k U x = position k U y) : x = y := by
  rcases lt_trichotomy (k x) (k y) with l|l|l
  · exact False.elim ((position_lt_of_lt k U hx l).ne eq)
  · exact ki l
  · exact False.elim ((position_lt_of_lt k U hy l).ne eq.symm)
/-- The two schemes share this truncation rule. The set U contains
the common dates of the two holders. The set V contains the dates of
one holder. If an address recurs, their common dates exhaust V. -/
theorem repeated_address {d : ℕ} {V : Finset A} (hd : 2 ≤ d)
    (ki : Function.Injective k) (sub : U ⊆ V) (cap : #V ≤ d)
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (eq : min (position k U x) (d-2) = min (position k U y) (d-2)) :
    U = V ∧ #V = d ∧
    (position k U x = d-2 ∧ position k U y = d-1 ∨
     position k U x = d-1 ∧ position k U y = d-2) := by
  have l := position_lt k U hx
  have r := position_lt k U hy
  have distinct : position k U x ≠ position k U y :=
    fun h ↦ ne (position_inj k U ki hx hy h)
  have size := card_le_card sub
  exact ⟨eq_of_subset_of_card_le sub (by omega),by omega,by omega⟩

end Rank

def stamp (e : Edge n) := toLex (last e, (Fintype.equivFin (Edge n)) e)
theorem stamp_inj : Function.Injective (stamp (n:=n)) := by
  intro e f h
  exact (Fintype.equivFin (Edge n)).injective (congrArg (fun x ↦ (ofLex x).2) h)

def idx (T : Family n) (u : Fin n) (e : Edge n) := position stamp (later T u) e
theorem Valid.idx_lt (g : Valid T d) (he : e ∈ T) (hu : u ∈ prev e) :
    idx T u e < d - #(back T u) := by
  have c := g.split u
  have b := position_lt stamp (later T u) (in_later.mpr ⟨he,hu⟩)
  unfold idx
  omega
theorem idx_eq (he : e ∈ T) (hu : u ∈ prev e) (hf : f ∈ T) (hv : u ∈ prev f)
    (eq : idx T u e = idx T u f) : e = f :=
  position_inj stamp _ stamp_inj (in_later.mpr ⟨he,hu⟩) (in_later.mpr ⟨hf,hv⟩) eq

theorem history_idx (T : Family n) (l : last e ≤ v) (u : Fin n) :
    idx (past T v) u e = idx T u e := by
  unfold idx position
  congr 1
  ext f
  simp only [mem_filter,in_later,in_past]
  refine ⟨fun z ↦ ⟨⟨z.1.1.1,z.1.2⟩,z.2⟩, fun z ↦ ⟨⟨⟨z.1.1,?_⟩,z.1.2⟩,z.2⟩⟩
  rcases Prod.Lex.toLex_lt_toLex.mp z.2 with a|⟨a,_⟩
  · exact (show last f < last e from a).le.trans l
  · exact (show last f = last e from a).le.trans l

def cut (d k : ℕ) : Fin (d+1) := if a : k < d then ⟨k,by omega⟩ else Fin.last d
theorem cut_eq {k j : ℕ} (hk : k < d) (hj : j < d) (h' : cut d k = cut d j) :
    k = j := by
  simpa only [cut,dif_pos hk,dif_pos hj,Fin.mk.injEq] using h'

end
end Hyper
