import Sharing.General.Price
import Sharing.Comparison.RestrictionToPairs

/-! # Replace one vertex of the five-cycle by a team

There are m + 5 participants. The team consists of the first m positions
and the final position. Leaving the last position unseen produces the
four-path and m isolated participants.
-/
namespace OnlineSharing.Five
open Hyper Finset
open scoped Classical
noncomputable section

variable (m : ℕ)
def x : Fin (m + 5) := ⟨m + 2, by omega⟩
def c : Fin (m + 5) := ⟨m, by omega⟩
def d : Fin (m + 5) := ⟨m + 1, by omega⟩
def y : Fin (m + 5) := ⟨m + 3, by omega⟩
def w : Fin (m + 5) := ⟨m + 4, by omega⟩
def team : Edge (m + 5) := univ.filter fun i ↦ i.val < m ∨ i.val = m + 4

/-- The three path edges and the two groups which require the whole team. -/
def family : Family (m + 5) :=
  {{x m, c m}, {c m, d m}, {d m, y m}, insert (x m) (team m), insert (y m) (team m)}

private theorem outside (i : Fin (m+5)) :
    i ∈ team m ↔ i ≠ x m ∧ i ≠ c m ∧ i ≠ d m ∧ i ≠ y m := by
  simp [team, Fin.ext_iff, x, c, d, y]
  omega

private theorem separated :
    x m ≠ c m ∧ x m ≠ d m ∧ x m ≠ y m ∧ c m ≠ d m ∧ c m ≠ y m ∧ d m ≠ y m ∧
    w m ∈ team m ∧ w m ≠ x m ∧ w m ≠ c m ∧ w m ≠ d m ∧ w m ≠ y m := by
  simp [team, Fin.ext_iff, x, c, d, y, w]

theorem degree_two (i : Fin (m + 5)) : #(incident (family m) i) = 2 := by
  obtain ⟨a,b,e,f,g,h,_,_,_,_,_⟩ := separated m
  have count (A B : Edge (m+5)) (ne : A ≠ B)
      (eq : incident (family m) i = {A,B}) : #(incident (family m) i) = 2 := by
    rw [eq]
    simp [ne]
  by_cases ix : i = x m
  · apply count {x m, c m} (insert (x m) (team m))
    · intro eq
      have : c m ∈ insert (x m) (team m) := eq ▸ (by simp : c m ∈ ({x m, c m} : Edge (m+5)))
      simp [outside, a.symm] at this
    simp [incident, family, filter_insert, filter_singleton, ix, outside, a, b, e]
  by_cases ic : i = c m
  · apply count {x m, c m} {c m, d m}
    · intro eq
      have : x m ∈ ({c m, d m} : Edge (m+5)) := eq ▸ (by simp : x m ∈ ({x m, c m} : Edge (m+5)))
      simp [a,b] at this
    simp [incident, family, filter_insert, filter_singleton, ic, outside, a.symm, f, g]
  by_cases id' : i = d m
  · apply count {c m, d m} {d m, y m}
    · intro eq
      have : c m ∈ ({d m, y m} : Edge (m+5)) := eq ▸ (by simp : c m ∈ ({c m, d m} : Edge (m+5)))
      simp [f,g] at this
    simp [incident, family, filter_insert, filter_singleton, id', outside, b.symm, f.symm, h]
  by_cases iy : i = y m
  · apply count {d m, y m} (insert (y m) (team m))
    · intro eq
      have : d m ∈ insert (y m) (team m) := eq ▸ (by simp : d m ∈ ({d m, y m} : Edge (m+5)))
      simp [outside, h] at this
    simp [incident, family, filter_insert, filter_singleton, iy, outside, e.symm, g.symm, h.symm]
  apply count (insert (x m) (team m)) (insert (y m) (team m))
  · intro eq
    have : x m ∈ insert (y m) (team m) := eq ▸ (by simp : x m ∈ insert (x m) (team m))
    simp [outside, e] at this
  simp [incident, family, filter_insert, filter_singleton, outside, ix, ic, id', iy]

theorem valid : Valid (family m) 2 := by
  obtain ⟨a,b,e,f,g,h,hw,hx,hc,hd,hy⟩ := separated m
  have n1 : ¬ team m ⊆ ({x m, c m} : Edge (m+5)) := fun sub ↦ by
    have := sub hw
    simp [hx,hc] at this
  have n2 : ¬ team m ⊆ ({c m, d m} : Edge (m+5)) := fun sub ↦ by
    have := sub hw
    simp [hc,hd] at this
  have n3 : ¬ team m ⊆ ({d m, y m} : Edge (m+5)) := fun sub ↦ by
    have := sub hw
    simp [hd,hy] at this
  constructor
  · intro u hu
    simp only [family, mem_insert, mem_singleton] at hu
    rcases hu with (rfl | rfl | rfl | rfl | rfl) <;> simp
  · intro u hu v hv sub
    simp only [family, mem_insert, mem_singleton] at hu hv
    rcases hu with (rfl | rfl | rfl | rfl | rfl) <;>
      rcases hv with (rfl | rfl | rfl | rfl | rfl) <;> first | rfl |
        simp [insert_subset_iff, outside, a, b, e, f, g, h, a.symm, b.symm, e.symm,
          f.symm, g.symm, h.symm, n1, n2, n3] at sub
  · exact fun i ↦ (degree_two m i).le

theorem induces : Induces (family m) (Arrival.block m) (m+4) := by
  intro u early
  have no : w m ∉ u := fun h ↦ (lt_irrefl (m+4)) (early _ h)
  have hw : w m ∈ team m := by simp [team, w]
  rw [PairBridge.is_edge]
  simp only [family, mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨x m, c m, Or.inl (Or.inl ⟨rfl,rfl⟩), rfl⟩
    · exact ⟨c m, d m, Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩)), rfl⟩
    · exact ⟨d m, y m, Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)), rfl⟩
    · exact (no (mem_insert_of_mem hw)).elim
    · exact (no (mem_insert_of_mem hw)).elim
  · rintro ⟨i, j, edge, rfl⟩
    change (i.val = (x m).val ∧ j.val = (c m).val ∨ i.val = (c m).val ∧ j.val = (x m).val) ∨
      (i.val = (c m).val ∧ j.val = (d m).val ∨ i.val = (d m).val ∧ j.val = (c m).val) ∨
      (i.val = (d m).val ∧ j.val = (y m).val ∨ i.val = (y m).val ∧ j.val = (d m).val) at edge
    simp only [← Fin.ext_iff] at edge
    rcases edge with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
      (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)) <;> simp [pair_comm]

/-- The same five minimal groups, parameterized by team size, force the
optimal leading saving even with every participant in exactly two groups. -/
theorem online :
    OnFamily (family m) (2 - 1 / (2 * ((m : ℝ) + 5) - 3)) ∧
    ∀ t, OnFamily (family m) t → 2 - 1 / (2 * ((m : ℝ) + 5) - 8) ≤ t := by
  constructor
  · obtain ⟨D, pos, works⟩ := Lines.inverse_linear (m+5) 2 (by omega) le_rfl
    exact ⟨D, pos, fun σ ↦ by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using works _ (permute_valid σ (valid m))⟩
  intro t cap
  obtain ⟨D, ok⟩ := restrict_graph (by omega) (induces m) cap
  rw [show 2 * ((m : ℝ) + 5) - 8 = 2 * m + 2 by ring]
  exact Arrival.price ok (Arrival.Fits.refl _ _)

end
end OnlineSharing.Five
