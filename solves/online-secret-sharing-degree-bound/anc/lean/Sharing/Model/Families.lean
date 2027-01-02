import Sharing.Model.FiniteEntropy

/-! # A universal policy for sets arriving online

A family is written in arrival coordinates. We quantify over every such family,
so all relabelings of every admissible instance are included. A report at v
contains precisely the minimal sets completed up to and including v.
-/
namespace Hyper
open Finset
noncomputable section
open scoped Classical
abbrev Edge (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Edge n)

variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n} {e f : Edge n} {u v w : Fin n}

def last (e : Edge n) := e.sup id
def prev (e : Edge n) := e.erase (last e)
def past (T : Family n) (v : Fin n) := T.filter fun e ↦ last e ≤ v
def back (T : Family n) (v : Fin n) := T.filter fun e ↦ last e = v
def later (T : Family n) (u : Fin n) := T.filter fun e ↦ u ∈ prev e
def incident (T : Family n) (u : Fin n) := T.filter fun e ↦ u ∈ e
def wins (T : Family n) (I : Edge n) := ∃ e ∈ T, e ⊆ I

structure Valid (T : Family n) (d : ℕ) : Prop where
  exists_mem : ∀ e ∈ T, e.Nonempty
  minimal : ∀ e ∈ T, ∀ f ∈ T, e ⊆ f → e = f
  degree : ∀ v, #(incident T v) ≤ d

theorem Valid.mem (g : Valid T d) (he : e ∈ T) : last e ∈ e := by
  obtain ⟨x,hx,ex⟩ := sup_mem_of_nonempty (f:=id) (g.exists_mem e he)
  unfold last
  rw [← ex]
  exact hx

theorem le_last (hu : u ∈ e) : u ≤ last e := le_sup (f:=id) hu
@[simp] theorem in_prev : u ∈ prev e ↔ u ∈ e ∧ u < last e := by
  simp only [prev,mem_erase]
  exact ⟨fun z ↦ ⟨z.2,lt_of_le_of_ne (le_last z.2) z.1⟩,fun z ↦ ⟨z.2.ne,z.1⟩⟩
@[simp] theorem in_back : e ∈ back T v ↔ e ∈ T ∧ last e = v := mem_filter
@[simp] theorem in_later : e ∈ later T u ↔ e ∈ T ∧ u ∈ prev e := mem_filter
@[simp] theorem in_past : e ∈ past T v ↔ e ∈ T ∧ last e ≤ v := mem_filter

theorem seen (T : Family n) (h : u ≤ v) : back (past T v) u = back T u := by
  ext e
  simp only [in_back,in_past]
  exact ⟨fun z ↦ ⟨z.1.1,z.2⟩,fun z ↦ ⟨⟨z.1,z.2 ▸ h⟩,z.2⟩⟩

theorem Valid.split (g : Valid T d) (u : Fin n) :
    #(back T u) + #(later T u) ≤ d := by
  have e : incident T u = back T u ∪ later T u := by
    ext e
    simp only [incident,mem_filter,mem_union,in_back,in_later,in_prev]
    constructor
    · rintro ⟨he,hu⟩
      rcases (le_last hu).eq_or_lt with k|k
      · exact .inl ⟨he,k.symm⟩
      · exact .inr ⟨he,hu,k⟩
    · rintro (⟨he,k⟩|⟨he,hu,_⟩)
      · exact ⟨he,k ▸ g.mem he⟩
      · exact ⟨he,hu⟩
  have dis : Disjoint (back T u) (later T u) := by
    refine disjoint_left.mpr ?_
    intro e he hl
    exact (in_prev.mp (in_later.mp hl).2).2.ne (in_back.mp he).2.symm
  have r := g.degree u
  rwa [e,card_union_of_disjoint dis] at r

theorem Valid.before (g : Valid T d) (he : e ∈ T) (hu : u ∈ prev e) : #(back T u) < d := by
  have h := g.split u
  have k := card_pos.mpr (show (later T u).Nonempty from ⟨e,in_later.mpr ⟨he,hu⟩⟩)
  omega

/-- Choose an element of a nonempty finite family, with an arbitrary default. -/
def select (U : Family n) : Edge n := if h : U.Nonempty then h.choose else ∅
omit [NeZero n] in
theorem selected {U : Family n} (h : U.Nonempty) : select U ∈ U := by
  rw [select,dif_pos h]
  exact h.choose_spec

def first (T : Family n) (v : Fin n) := select (back T v)
def second (T : Family n) (v : Fin n) := select ((back T v).erase (first T v))

theorem two (hd : 2 ≤ d) (eq : #(back T v) = d) :
    first T v ∈ back T v ∧ second T v ∈ back T v ∧ first T v ≠ second T v := by
  have h : first T v ∈ back T v := selected (card_pos.mp (by omega))
  have h2 : ((back T v).erase (first T v)).Nonempty := by
    rw [←card_pos,card_erase_of_mem h]
    omega
  have z : second T v ∈ (back T v).erase (first T v) := selected h2
  exact ⟨h,(mem_erase.mp z).2,(mem_erase.mp z).1.symm⟩

theorem missing {I : Edge n} (no : ¬wins T I) (he : e ∈ T) (hv : last e ∈ I) :
    ∃ i ∈ prev e, i ∉ I := by
  by_contra! all
  apply no
  refine ⟨e,he,?_⟩
  intro j hj
  by_cases e' : j = last e
  · rwa [e']
  · exact all j (mem_erase.mpr ⟨e',hj⟩)

end
end Hyper
