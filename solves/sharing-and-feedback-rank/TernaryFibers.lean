import UniversalFeedbackRank
import MaskFibers

namespace OrientationRectangles.Deletion.Expansion
variable {I : Type*}

def armsEquiv : Arms ≃ Fin 3 where
  toFun
    | .left => 0
    | .right => 1
    | .both => 2
  invFun i := if i = 0 then .left else if i = 1 then .right else .both
  left_inv a := by cases a <;> decide
  right_inv i := by fin_cases i <;> decide

instance : Fintype Arms := Fintype.ofEquiv (Fin 3) armsEquiv.symm

theorem arms_card : Fintype.card Arms = 3 := by
  rw [Fintype.card_congr armsEquiv,Fintype.card_fin]

theorem marked_injective {a b : Arms} (h : ∀ v, marked a v ↔ marked b v) : a = b := by
  have l := h false
  have r := h true
  cases a <;> cases b <;> simp_all [marked]

theorem has_mark (a : Arms) : ∃ b, marked a b := by
  cases a <;> simp [marked]

theorem seen_congr (D : Diagram I) (A O : Set I) {p q : I → Arms}
    (h : ∀ i, Seen D A O p i → p i = q i) (i : I) :
    Seen D A O p i ↔ Seen D A O q i := by
  constructor
  · intro s
    induction s with
    | root hi ho => exact .root hi ho
    | @read i j old ok link ih => exact .read ih ok ((h i old) ▸ link)
  · intro s
    induction s with
    | root hi ho => exact .root hi ho
    | @read i j _ ok link ih => exact .read ih ok ((h i ih).symm ▸ link)

theorem visible_eq_iff (D : Diagram I) (A O : Set I) (p q : I → Arms) :
    visible D A O p = visible D A O q ↔ ∀ i, Seen D A O p i → p i = q i := by
  constructor
  · intro eq i si
    obtain ⟨b,hb⟩ := has_mark (p i)
    have x : (i,b) ∈ visible D A O q := eq ▸ (show (i,b) ∈ visible D A O p from ⟨si,hb⟩)
    apply marked_injective
    intro v
    have pair := Set.ext_iff.mp eq (i,v)
    simpa [visible,si,x.1] using pair
  · intro h
    ext ⟨i,b⟩
    change (Seen D A O p i ∧ marked (p i) b) ↔ _
    by_cases s : Seen D A O p i
    · have t := (seen_congr D A O h i).mp s
      simp [visible,s,t,h i s]
    · have t := (seen_congr D A O h i).not.mp s
      simp [visible,s,t]

noncomputable def ternaryOutside (D : Diagram I) (A O : Set I) (p : I → Arms) :
    {q // visible D A O q = visible D A O p} ≃ ({i // ¬ Seen D A O p i} → Arms) := by
  classical
  let fill (f : {i // ¬ Seen D A O p i} → Arms) (i : I) : Arms :=
    if h : Seen D A O p i then p i else f ⟨i,h⟩
  have good (f) : visible D A O (fill f) = visible D A O p :=
    ((visible_eq_iff D A O p (fill f)).2 (fun i hi => by simp [fill,hi])).symm
  refine ⟨fun q i => q.val i.val,fun f => ⟨fill f,good f⟩,?_,?_⟩
  · intro q
    apply Subtype.ext
    funext i
    by_cases hi : Seen D A O p i
    · simpa [fill,hi] using (visible_eq_iff D A O p q.val).1 q.property.symm i hi
    · simp [fill,hi]
  · intro f
    funext i
    simp [fill,i.property]

def single (b : Bool) : Arms := if b then .right else .left

theorem single_eq (D : Diagram I) (o : I → Bool) (i : I) (j : I) :
    j ∈ predecessors D i (single (o i)) ↔ D.reads i (o i) j := by
  cases o i <;> simp [predecessors,marked,single]

theorem seen_single (D : Diagram I) (o : I → Bool) (i : I) :
    Seen D Set.univ D.outputs (single ∘ o) i ↔ Reached D o i := by
  constructor
  · intro h
    induction h with
    | root _ ho => exact .output ho
    | read _ _ link ih => exact .reader ih ((single_eq D o _ _).1 link)
  · intro h
    induction h with
    | output ho => exact .root (Set.mem_univ _) ho
    | reader _ link ih => exact .read ih (Set.mem_univ _) ((single_eq D o _ _).2 link)

theorem visible_single (D : Diagram I) (o : I → Bool) :
    visible D Set.univ D.outputs (single ∘ o) = mask D o := by
  ext ⟨i,b⟩
  simp only [visible,Set.mem_ofPred_eq,seen_single,Function.comp_apply,mask]
  cases h : o i <;> cases b <;> simp [single,marked]

variable {k : Nat}
abbrev Traces (D : Diagram (Fin k)) := Set.range (visible D Set.univ D.outputs)

noncomputable instance (D : Diagram (Fin k)) : Fintype (Traces D) := Fintype.ofFinite _

noncomputable def castCut (D : Diagram (Fin k)) : Masks D ↪ Traces D where
  toFun m := ⟨m.val,by obtain ⟨o,ho⟩ := m.property; exact ⟨single ∘ o,(visible_single D o).trans ho⟩⟩
  inj' _ _ h := Subtype.ext (congrArg (fun t : Traces D => t.val) h)

noncomputable def ternaryMult (D : Diagram (Fin k)) (t : Traces D) : Nat :=
  Nat.card {q : Fin k → Arms // visible D Set.univ D.outputs q = t.val}

theorem ternary_fiber (D : Diagram (Fin k)) (p : Fin k → Arms) :
    ternaryMult D ⟨visible D Set.univ D.outputs p,p,rfl⟩ =
      3^Nat.card {i // ¬ Seen D Set.univ D.outputs p i} := by
  classical
  unfold ternaryMult
  rw [Nat.card_congr (ternaryOutside D Set.univ D.outputs p)]
  simp [Nat.card_eq_fintype_card,arms_card]

theorem ternary_fiber_sum (D : Diagram (Fin k)) :
    ∑ m : Traces D, ternaryMult D m = 3^k := by
  classical
  let proj := Set.rangeFactorization (visible D Set.univ D.outputs)
  have eq (m : Traces D) : ternaryMult D m = Fintype.card {o // proj o = m} := by
    let e : {o // visible D Set.univ D.outputs o = m.val} ≃ {o // proj o = m} :=
      Equiv.subtypeEquivRight (fun _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩)
    exact (Nat.card_congr e).trans Nat.card_eq_fintype_card
  simp_rw [eq]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv proj)]
  simp [arms_card]

theorem fiber_growth (h : ℕ) : 2*(2^h-1) ≤ 3^h-1 := by
  induction h with
  | zero => decide
  | succ n ih =>
    have a : 0 < 2^n := by positivity
    have b : 0 < 3^n := by positivity
    simp only [pow_succ]
    omega

theorem fiber_dominates (D : Diagram (Fin k)) (m : Masks D) :
    2 * (multiplicity D m - 1) ≤ ternaryMult D (castCut D m) - 1 := by
  classical
  rcases m with ⟨_,o,rfl⟩
  have eq : castCut D ⟨mask D o,o,rfl⟩ =
      ⟨visible D Set.univ D.outputs (single ∘ o),single ∘ o,rfl⟩ :=
    Subtype.ext (visible_single D o).symm
  rw [eq,ternary_fiber,fiber_exact]
  have e := Equiv.subtypeEquivRight (fun i => (seen_single D o i).not)
  rw [Nat.card_congr e]
  exact fiber_growth _

noncomputable def keyEquivTraces (D : Diagram (Fin k)) : MaskKeys D ≃ Traces D := by
  classical
  refine ⟨fun s => ⟨s.val,s.property⟩,fun t => ⟨t.val.toFinset,?_⟩,?_,?_⟩
  · obtain ⟨p,hp⟩ := t.property
    exact ⟨p,hp.trans (Set.coe_toFinset _).symm⟩
  · intro s
    apply Subtype.ext
    simp
  · intro t
    apply Subtype.ext
    exact Set.coe_toFinset _

/-- The deficit in algebraic rank is at least twice the deficit in the
    binary cut count, measured in the universal matrix of the given diagram. -/
theorem rank_defect (D : Diagram (Fin k)) (K : Type*) [Field K] :
    2 * (2^k - maskCount D) ≤ 3^k - (zeroMatrix D K).rank := by
  classical
  have pos (t : Traces D) : 1 ≤ ternaryMult D t := by
    rcases t with ⟨_,p,rfl⟩
    rw [ternary_fiber]
    exact Nat.one_le_pow _ _ (by decide)
  have cmp : ∑ t : Masks D, 2 * (multiplicity D t - 1) ≤
      ∑ z : Traces D, (ternaryMult D z - 1) := by
    calc
      _ ≤ ∑ t : Masks D, (ternaryMult D (castCut D t) - 1) :=
        Finset.sum_le_sum (fun t _ => fiber_dominates D t)
      _ = ∑ t ∈ Finset.univ.map (castCut D), (ternaryMult D t - 1) := by simp [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [← Finset.mul_sum,Finset.sum_tsub_distrib _ (fun t _ => fiber_positive D t),
      Finset.sum_tsub_distrib _ (fun t _ => pos t),fiber_sum,ternary_fiber_sum] at cmp
  rw [exact_ternary_rank,Nat.card_congr (keyEquivTraces D)]
  simpa [maskCount,Nat.card_eq_fintype_card] using cmp

#print axioms ternaryOutside
#print axioms ternary_fiber_sum
#print axioms rank_defect
end OrientationRectangles.Deletion.Expansion
