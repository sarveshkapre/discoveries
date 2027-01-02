import Sharing.Small.Check

/-! # A complete list of cases, discarding singleton roles
-/
namespace ShortTable
open Hyper Finset
noncomputable section

variable {n : ℕ} [NeZero n]

variable {T : Family n} {G : Scene n} {H : Group n}

def people (n : ℕ) := List.finRange n

omit [NeZero n] in
theorem present (i : Fin n) : i ∈ people n := by simp [people]

def listOf (I : Edge n) := (people n).filter fun i ↦ decide (i ∈ I)

omit [NeZero n] in
@[simp] theorem member {i : Fin n} {I : Edge n} : i ∈ listOf I ↔ i ∈ I := by
  simp [listOf,present]

omit [NeZero n] in
@[simp] theorem lists (I : Edge n) : (listOf I).toFinset = I := by ext; simp

def catalog (n : ℕ) : Scene n :=
  (people n).sublists.filter fun e ↦ decide (2 ≤ e.length)

def trim (T : Family n) := (catalog n).filter fun g ↦ decide (g.toFinset ∈ T)

omit [NeZero n] in
theorem listed {e : Edge n} (he : e ∈ T) (m : 2 ≤ #e) : listOf e ∈ trim T := by
  have len := List.toFinset_card_le (l:=listOf e)
  rw [lists] at len
  have sub : listOf e ∈ (people n).sublists := List.mem_sublists.mpr List.filter_sublist
  simp [trim,catalog,sub,m.trans len,he]

def covers (g h : Group n) := g.all fun i ↦ h.contains i

omit [NeZero n] in
theorem covers_iff (g h : Group n) : covers g h = true ↔ g.toFinset ⊆ h.toFinset := by
  simp [covers,subset_iff]

/-- Only configurations of minimal groups and degrees up to two survive. -/
def allow (G : Scene n) :=
  (G.all fun e ↦ G.all fun f ↦ !covers e f || covers f e) &&
  (people n).all fun i ↦ ((G.filter fun e ↦ e.contains i).length ≤ 2 : Bool)

def grow (e : Group n) (R : List (Scene n)) :=
  R ++ ((R.filter fun G ↦ allow (e::G)).map fun G ↦ e::G)

def casesOf (L : Scene n) : List (Scene n) := L.foldr grow [[]]

omit [NeZero n] in
theorem allowed (h : Valid T 2) (m : ∀ g ∈ G, g.toFinset ∈ T)
    (nodup : (G.map List.toFinset).Nodup) : allow G = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro e he
    apply List.all_eq_true.mpr
    intro f hf
    by_cases sub : covers e f = true
    · have y := h.minimal _ (m e he) _ (m f hf) ((covers_iff _ _).mp sub)
      simp [sub,covers_iff,y]
    simp [sub]
  intro i _
  let R := G.filter fun e ↦ e.contains i
  have sub : R.Sublist G := List.filter_sublist
  have nd := (sub.map List.toFinset).nodup nodup
  have small : (R.map List.toFinset).toFinset ⊆ incident T i := by
    intro e he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨z,k⟩ := List.mem_filter.mp hg
    simpa [incident,m g z] using k
  have len := (card_le_card small).trans (h.degree i)
  rw [List.toFinset_card_of_nodup nd,List.length_map] at len
  exact decide_eq_true len

omit [NeZero n] in
theorem complete_aux (h : Valid T 2) (L : Scene n) (nd : (L.map List.toFinset).Nodup) :
    L.filter (fun g ↦ decide (g.toFinset ∈ T)) ∈ casesOf L := by
  induction L with
  | nil => simp [casesOf]
  | cons g L ih =>
    have rest := ih (List.nodup_cons.mp nd).2
    let R := L.filter fun g ↦ decide (g.toFinset ∈ T)
    change _ ∈ grow g (casesOf L)
    by_cases a : g.toFinset ∈ T
    · rw [List.filter_cons_of_pos (by simpa using a)]
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨R,List.mem_filter.mpr ⟨rest,allowed h ?_ ?_⟩,rfl⟩
      · simp [R,a]
      exact ((List.filter_sublist (l:=L) (p:=fun i ↦ decide (i.toFinset ∈ T))).cons_cons g
        |>.map List.toFinset).nodup nd
    rw [List.filter_cons_of_neg (by simpa using a)]
    exact List.mem_append_left _ rest

end
end ShortTable
