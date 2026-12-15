import TernaryCuts
import ZetaRank

namespace OrientationRectangles.Deletion.Expansion
open scoped BigOperators Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def key (t : Term I) : Finset (I × Bool) := by
  classical
  exact t.1.toFinset

omit [DecidableEq I] in
@[simp] theorem coe_key (t : Term I) : (key t : Set (I × Bool)) = t.1 := by
  classical
  simp [key]

def coefficient (ts : List (Term I)) (s : Finset (I × Bool)) : ℤ :=
  (ts.map (fun t => if key t = s then t.2 else 0)).sum

@[simp] theorem coefficient_cons (t : Term I) (ts : List (Term I)) (s : Finset (I × Bool)) :
    coefficient (t :: ts) s = (if key t = s then t.2 else 0) + coefficient ts s := by
  simp [coefficient]

theorem coefficient_missing (ts : List (Term I)) (s : Finset (I × Bool))
    (h : ∀ t ∈ ts, key t ≠ s) : coefficient ts s = 0 := by
  induction ts with
  | nil => simp [coefficient]
  | cons t ts ih =>
    simp [h t (by simp),ih (fun v hv => h _ (by simp [hv]))]

theorem coefficient_read {ts : List (Term I)} (unique : ts.Pairwise distinct)
    (t : Term I) (ht : t ∈ ts) : coefficient ts (key t) = t.2 := by
  induction ts with
  | nil => simp at ht
  | cons v vs ih =>
    have ⟨first,later⟩ := List.pairwise_cons.mp unique
    rw [List.mem_cons] at ht
    rcases ht with rfl|hv
    · have emptyTail : ∀ w ∈ vs, key w ≠ key t := by
        intro w hw eq
        apply first w hw
        simpa using congrArg (fun a : Finset (I × Bool) => (a : Set (I × Bool))) eq.symm
      simp [coefficient_missing vs (key t) emptyTail]
    · have different : key v ≠ key t := by
        intro eq
        apply first t hv
        simpa using congrArg (fun a : Finset (I × Bool) => (a : Set (I × Bool))) eq
      simp [different,ih later hv]

theorem coefficient_support {ts : List (Term I)} (unique : ts.Pairwise distinct)
    (signed : ∀ t ∈ ts, t.2 = 1 ∨ t.2 = -1) (s : Finset (I × Bool)) :
    (coefficient ts s = 0 ∨ coefficient ts s = 1 ∨ coefficient ts s = -1) ∧
      (coefficient ts s ≠ 0 ↔ ∃ t ∈ ts, t.1 = (s : Set (I × Bool))) := by
  classical
  by_cases occurs : ∃ t ∈ ts, key t = s
  · obtain ⟨t,ht,rfl⟩ := occurs
    rw [coefficient_read unique t ht]
    have h := signed t ht
    refine ⟨Or.inr h,?_⟩
    exact ⟨fun _ => ⟨t,ht,(coe_key t).symm⟩,fun _ => by rcases h with h|h <;> omega⟩
  · have absent : ∀ t ∈ ts, key t ≠ s := fun t ht eq => occurs ⟨t,ht,eq⟩
    rw [coefficient_missing ts s absent]
    refine ⟨Or.inl rfl,?_⟩
    constructor
    · simp
    · rintro ⟨t,ht,eq⟩
      exact (absent t ht (Finset.coe_injective ((coe_key t).trans eq))).elim

theorem cube_delta {α : Type*} [Fintype α] [DecidableEq α]
    (s a b : Finset α) (n : ℤ) :
    ZetaRank.cubeMatrix (fun v => if s = v then n else 0) a b =
      if s ⊆ a ∩ b then n else 0 := by
  classical
  unfold ZetaRank.cubeMatrix
  calc
    _ = ∑ v : Finset α, if v = s then (if s ⊆ a ∩ b then n else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases eq : v = s
      · subst v
        simp
      · simp [eq,Ne.symm eq]
    _ = _ := by simp

theorem cube_add {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Finset α → ℤ) (a b : Finset α) :
    ZetaRank.cubeMatrix (fun v => f v + g v) a b =
      ZetaRank.cubeMatrix f a b + ZetaRank.cubeMatrix g a b := by
  classical
  unfold ZetaRank.cubeMatrix
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp

theorem cube_eval (ts : List (Term I)) (a b : Finset (I × Bool)) :
    ZetaRank.cubeMatrix (coefficient ts) a b =
      (ts.map (termValue ((↑(a ∩ b) : Set (I × Bool))ᶜ))).sum := by
  classical
  induction ts with
  | nil => simp [coefficient,ZetaRank.cubeMatrix]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    have eq : coefficient (t :: ts) = fun v =>
        (if key t = v then t.2 else 0) + coefficient ts v := funext (coefficient_cons t ts)
    rw [eq,cube_add,cube_delta,ih]
    congr 1
    have test : Disjoint t.1 ((↑(a ∩ b) : Set (I × Bool))ᶜ) ↔ key t ⊆ a ∩ b := by
      rw [Set.disjoint_compl_right_iff_subset]
      rw [← coe_key t]
      rfl
    simp only [termValue,indicator,test]
    split_ifs <;> simp

omit [Fintype I] [DecidableEq I] in
theorem rejects_univ (D : Diagram I) (raw : Set (I × Bool)) :
    reject D Set.univ D.outputs raw ↔ ¬ accepts D raw := by
  classical
  have eq : stepOn D Set.univ raw = advance D raw := by
    ext s i
    simp [stepOn,advance]
  simp [reject,state,eq,accepts]

/-- Index both shores by their absent raw bits. The two raw words are joined
    at the input, so exactly the intersection of the two absence sets survives. -/
def zeroMatrix (D : Diagram I) (K : Type*) [Field K] :
    Matrix (Finset (I × Bool)) (Finset (I × Bool)) K := by
  classical
  exact fun a b => if accepts D ((↑(a ∩ b) : Set (I × Bool))ᶜ) then 0 else 1

def MaskKeys (D : Diagram I) :=
  {s : Finset (I × Bool) // ∃ p, visible D Set.univ D.outputs p = (s : Set (I × Bool))}

theorem exact_ternary_rank (D : Diagram I) (K : Type*) [Field K] :
    (zeroMatrix D K).rank = Nat.card (MaskKeys D) := by
  classical
  obtain ⟨ts,uniq,units,masks,valueLaw⟩ := ternary_support D Finset.univ D.outputs
  simp only [Finset.coe_univ] at masks valueLaw
  have entries (a b : Finset (I × Bool)) :
      ZetaRank.cubeMatrix (coefficient ts) a b =
        indicator (¬ accepts D ((↑(a ∩ b) : Set (I × Bool))ᶜ)) := by
    rw [cube_eval,valueLaw,rejects_univ]
  have fields : zeroMatrix D K = ZetaRank.cubeMatrix (fun s => (coefficient ts s : K)) := by
    ext a b
    have h := congrArg (Int.cast (R := K)) (entries a b)
    simp only [ZetaRank.cubeMatrix,Int.cast_sum,Int.cast_ite,Int.cast_zero] at h
    by_cases yes : accepts D ((↑(a ∩ b) : Set (I × Bool))ᶜ) <;>
      simpa [zeroMatrix,ZetaRank.cubeMatrix,indicator,yes] using h.symm
  rw [fields,ZetaRank.rank_over_every_field K _ (fun s => (coefficient_support uniq units s).1)]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro s
  exact ((coefficient_support uniq units s).2).trans (masks _)

#print axioms exact_ternary_rank
end
end OrientationRectangles.Deletion.Expansion
