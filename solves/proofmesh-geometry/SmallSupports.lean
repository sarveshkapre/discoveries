import ExactTime

/- Helly bounds for the fixed presentation with seven variables, over the reals.
A support is a subset of the original indexed inequalities. -/
namespace ProofMesh.Support
open Linear Algorithm Spec Proof

abbrev Space := Fin 7 → ℝ
abbrev Rows := List (Row 7)
abbrev allRows (rs : Rows) := Finset.range rs.length

def entry (rs : Rows) (i : Nat) := rs[i]?.getD ⟨fun _ => 0,0⟩

def Meets (rs : Rows) (s : Finset Nat) (x : Space) :=
  ∀ i ∈ s, 0 ≤ (entry rs i).value x

def Refutes (rs : Rows) (s : Finset Nat) :=
  ∀ x, Meets rs s x → False

def Lower (rs : Rows) (s : Finset Nat) (t : ℝ) :=
  ∀ x, Meets rs s x → t ≤ x 6

def Upper (rs : Rows) (s : Finset Nat) (t : ℝ) :=
  ∀ x, Meets rs s x → x 6 ≤ t

theorem meets_all (rs : Rows) (x : Space) :
    Meets rs (allRows rs) x ↔ ∀ r ∈ rs, 0 ≤ r.value x := by
  constructor
  · intro h r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    simpa [entry,List.getElem?_eq_getElem hi] using h i (Finset.mem_range.mpr hi)
  · intro h i hi
    have he := Finset.mem_range.mp hi
    simpa [entry,List.getElem?_eq_getElem he] using h rs[i] (List.getElem_mem he)

private theorem half (r : Row 7) : Convex ℝ {x : Space | 0 ≤ r.value x} := by
  let f : Space → ℝ := fun x => ∑ i, (r.coef i : ℝ) * x i
  have lin : IsLinearMap ℝ f := by
    constructor
    · intro x y
      simp [f,mul_add,Finset.sum_add_distrib]
    · intro a x
      simp [f,Finset.mul_sum,mul_left_comm]
  simpa only [neg_le_iff_add_nonneg',f,Row.value] using convex_halfSpace_ge lin (-(r.bias:ℝ))

private theorem small_empty (F : Nat → Set Space) (s : Finset Nat)
    (h : ∀ i ∈ s, Convex ℝ (F i))
    (empty : ∀ x, (∀ i ∈ s, x ∈ F i) → False) :
    ∃ u ⊆ s, u.card ≤ 8 ∧ ∀ x, (∀ i ∈ u, x ∈ F i) → False := by
  by_contra! hg
  have hi : (⋂ i ∈ s, F i).Nonempty := by
    apply Convex.helly_theorem' h
    intro u hu hc
    have h8 : u.card ≤ 8 := by simpa using hc
    obtain ⟨x,hx⟩ := hg u hu h8
    exact ⟨x,Set.mem_iInter₂.mpr hx.1⟩
  obtain ⟨x,hx⟩ := hi
  exact empty x (Set.mem_iInter₂.mp hx)

theorem eight (rs : Rows) (h : ¬Feasible rs) :
    ∃ u ⊆ allRows rs, u.card ≤ 8 ∧ Refutes rs u := by
  exact small_empty (fun i => {x | 0 ≤ (entry rs i).value x}) (allRows rs)
    (fun _ _ => half _) (fun x hx => h ⟨x,(meets_all _ _).mp hx⟩)

/-- Add one convex set of forbidden assignments. Every obstruction must use it. -/
theorem seven (rs : Rows) (h : Feasible rs) (K : Set Space) (hv : Convex ℝ K)
    (bad : ∀ x, Meets rs (allRows rs) x → x ∈ K → False) :
    ∃ u ⊆ allRows rs, u.card ≤ 7 ∧ ∀ x, Meets rs u x → x ∈ K → False := by
  let j := rs.length
  let F := fun i : Nat => if i = j then K else {x : Space | 0 ≤ (entry rs i).value x}
  have hF (i : Nat) (hi : i ≠ j) : F i = {x : Space | 0 ≤ (entry rs i).value x} := by
    simp [F,hi]
  have v : ∀ i ∈ insert j (allRows rs), Convex ℝ (F i) := by
    intro i _
    by_cases hi : i = j
    · simpa [F,hi] using hv
    · rw [hF i hi]
      exact half _
  have impossible : ∀ x, (∀ i ∈ insert j (allRows rs), x ∈ F i) → False := by
    intro x hx
    apply bad x
    · intro i hi
      have hne := ne_of_lt (Finset.mem_range.mp hi)
      have hxi := hx i (Finset.mem_insert_of_mem hi)
      rw [hF i hne] at hxi
      exact hxi
    · simpa [F] using hx j (Finset.mem_insert_self _ _)
  obtain ⟨u,hu,hc,hx⟩ := small_empty F _ v impossible
  have hj : j ∈ u := by
    by_contra hm
    obtain ⟨x,hs⟩ := h
    apply hx x
    intro i hi
    have hne : i ≠ j := by rintro rfl; contradiction
    rw [hF i hne]
    exact (meets_all rs x).mpr hs i ((Finset.mem_insert.mp (hu hi)).resolve_left hne)
  refine ⟨u.erase j,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    exact (Finset.mem_insert.mp (hu hi)).resolve_left hne
  · rw [Finset.card_erase_of_mem hj]
    omega
  · intro x hs hk
    apply hx x
    intro i hi
    by_cases hne : i = j
    · simpa [F,hne] using hk
    · rw [hF i hne]
      exact hs i (Finset.mem_erase.mpr ⟨hne,hi⟩)

private theorem timeLinear : IsLinearMap ℝ (fun x : Space => x 6) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem window_supports (q : Sweep) (a b : Face) (h : CloseDuring q a b) :
    let rs := sweepSystem q a b
    let w := timeWindow q a b
    (∃ u ⊆ allRows rs, u.card ≤ 7 ∧ Lower rs u w.1) ∧
    (∃ u ⊆ allRows rs, u.card ≤ 7 ∧ Upper rs u w.2) := by
  let rs := sweepSystem q a b
  let w := timeWindow q a b
  have hf : Feasible rs := (feasible_correct _).mp ((sweep_pair_correct q a b).mpr h)
  have hw (x : Space) (hx : Meets rs (allRows rs) x) : Holds w (x 6) :=
    (timeWindow_correct q a b _).mpr (sweep_contact_at q a b x ((meets_all _ _).mp hx))
  constructor
  · obtain ⟨u,hu,hc,hb⟩ := seven rs hf _ (convex_halfSpace_lt timeLinear (w.1:ℝ))
      (fun x hx ht => (not_lt.mpr (hw x hx).1) ht)
    exact ⟨u,hu,hc,fun x hx => le_of_not_gt (hb x hx)⟩
  · obtain ⟨u,hu,hc,hb⟩ := seven rs hf _ (convex_halfSpace_gt timeLinear (w.2:ℝ))
      (fun x hx ht => (not_lt.mpr (hw x hx).2) ht)
    exact ⟨u,hu,hc,fun x hx => le_of_not_gt (hb x hx)⟩

end ProofMesh.Support

#print axioms ProofMesh.Support.eight
#print axioms ProofMesh.Support.seven
#print axioms ProofMesh.Support.window_supports
