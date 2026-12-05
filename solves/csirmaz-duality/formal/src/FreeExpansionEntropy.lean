import EntropyReindex
import FreeExpansion

/-! Construct the free expansion by adding one unit-rank point at a time,
anchored at its parent group, while retaining the original coordinates.
The minimum formula is proved for every intermediate set of added points. -/
namespace CsirmazAudit
open Finset

variable {G P : Type} [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]

private noncomputable def anchoredRank (r : Finset G → ℕ) (color : P → G)
    (A : Finset G) (C : Finset P) : ℕ :=
  sInf (Set.range fun J : {J : Finset G // A ⊆ J} ↦ r J.val + outside color C J.val)

private theorem anchored_le (r : Finset G → ℕ) (color : P → G)
    (A J : Finset G) (C : Finset P) (incl : A ⊆ J) :
    anchoredRank r color A C ≤ r J + outside color C J  := by
  apply Nat.sInf_le
  exact ⟨(⟨J,incl⟩ : {K : Finset G // A ⊆ K}), rfl⟩

private theorem anchored_attains (r : Finset G → ℕ) (color : P → G)
    (A : Finset G) (C : Finset P) :
    ∃ J : Finset G, A ⊆ J ∧ r J + outside color C J = anchoredRank r color A C := by
  have : Nonempty {J : Finset G // A ⊆ J} := ⟨⟨A, Finset.Subset.rfl⟩⟩
  obtain ⟨J, eq⟩ := Nat.sInf_mem (Set.range_nonempty
    (fun J : {J : Finset G // A ⊆ J} ↦ r J.val + outside color C J.val))
  exact ⟨J.val, J.property, eq⟩

private theorem outside_insert_new (color : P → G) (C : Finset P) (J : Finset G) (x : P)
    (fresh : x ∉ C) :
    outside color (insert x C) J = outside color C J + if color x ∈ J then 0 else 1 := by
  unfold outside
  rw [← show (∑ y : P, if y = x ∧ color x ∉ J then 1 else 0) =
      (if color x ∈ J then 0 else 1 : ℕ) by
      by_cases j : color x ∈ J <;> simp [j], ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases eq : y = x
  · subst y
    by_cases j : color x ∈ J <;> simp [fresh,j]
  · simp [eq]

private theorem anchored_step (r : Finset G → ℕ) (color : P → G) (A : Finset G)
    (C : Finset P) (x : P) (fresh : x ∉ C) :
    anchoredRank r color A (insert x C) =
      min (anchoredRank r color (insert (color x) A) C) (anchoredRank r color A C + 1) := by
  have formula (J : Finset G) := outside_insert_new color C J x fresh
  apply le_antisymm
  · apply le_min
    · obtain ⟨J,hJ,eq⟩ := anchored_attains r color (insert (color x) A) C
      have edge : color x ∈ J := hJ (Finset.mem_insert_self _ _)
      have ub := anchored_le r color A J (insert x C) ((Finset.subset_insert _ _).trans hJ)
      simpa [formula, edge, eq] using ub
    · obtain ⟨J,hJ,eq⟩ := anchored_attains r color A C
      have ub := anchored_le r color A J (insert x C) hJ
      rw [formula] at ub
      by_cases edge : color x ∈ J <;> simp [edge, ← eq] at * <;> omega
  · obtain ⟨J,hJ,eq⟩ := anchored_attains r color A (insert x C)
    rw [formula] at eq
    by_cases edge : color x ∈ J
    · have u := anchored_le r color (insert (color x) A) J C (Finset.insert_subset edge hJ)
      exact (min_le_left _ _).trans (u.trans_eq (by simpa [edge] using eq))
    · have u := anchored_le r color A J C hJ
      have lt := Nat.add_le_add_right u 1
      exact (min_le_right _ _).trans (lt.trans_eq (by simpa [edge, Nat.add_assoc] using eq))

private def groups (S : Finset (G ⊕ P)) : Finset G :=
  Finset.univ.filter (fun g ↦ Sum.inl g ∈ S)

private def children (S : Finset (G ⊕ P)) : Finset P :=
  Finset.univ.filter (fun x ↦ Sum.inr x ∈ S)

private noncomputable def intermediate (r : Finset G → ℕ) (color : P → G)
    (I : Finset P) (S : Finset (G ⊕ P)) : ℕ :=
  anchoredRank r color (groups S) (children S ∩ I)

private def replace (x : P) (y : G ⊕ P) : Option (G ⊕ P) :=
  if y = Sum.inr x then none else some y

private theorem replace_old (x : P) (S : Finset (G ⊕ P)) :
    oldPart (S.image (replace x)) = S.erase (Sum.inr x) := by
  ext y
  rw [mem_oldPart, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨z,hz,eq⟩
    by_cases h : z = Sum.inr x
    · simp [replace,h] at eq
    · have r : z = y := Option.some.inj (by simpa [replace,h] using eq)
      exact ⟨r ▸ h, r ▸ hz⟩
  · rintro ⟨hy,hS⟩
    exact ⟨y,hS,by simp [replace,hy]⟩

private theorem replace_new (x : P) (S : Finset (G ⊕ P)) :
    none ∈ S.image (replace x) ↔ Sum.inr x ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z,hz,eq⟩
    by_cases h : z = Sum.inr x
    · exact h ▸ hz
    · simp [replace,h] at eq
  · intro h
    exact ⟨_,h,by simp [replace]⟩

private theorem intermediate_empty (r : Finset G → ℕ) (color : P → G)
    (mon : Monotone r) (S : Finset (G ⊕ P)) :
    intermediate r color ∅ S = r (groups S) := by
  unfold intermediate
  simp only [Finset.inter_empty]
  apply le_antisymm
  · simpa [outside] using anchored_le r color (groups S) (groups S) ∅ Finset.Subset.rfl
  · obtain ⟨J,hJ,eq⟩ := anchored_attains r color (groups S) ∅
    rw [← eq]
    exact (mon hJ).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 1500000 in
private theorem intermediate_step (r : Finset G → ℕ) (color : P → G)
    (I : Finset P) (x : P) (fresh : x ∉ I) (S : Finset (G ⊕ P)) :
    principalProfile (fun S ↦ (intermediate r color I S : ℝ)) (Sum.inl (color x)) 1
        (S.image (replace x)) = (intermediate r color (insert x I) S : ℝ) := by
  have groupErased : groups (S.erase (Sum.inr x)) = groups S := by ext; simp [groups]
  have childErased : children (S.erase (Sum.inr x)) ∩ I = children S ∩ I := by
    ext y
    by_cases eq : y = x
    · subst y; simp [fresh]
    · simp [children, eq]
  have groupInsert : groups (insert (Sum.inl (color x)) (S.erase (Sum.inr x))) =
      insert (color x) (groups S) := by
    ext y
    by_cases e : y = color x <;> simp [groups,e]
  have childInsert : children (insert (Sum.inl (color x)) (S.erase (Sum.inr x))) ∩ I =
      children S ∩ I := by
    rw [← childErased]
    congr 1
    ext y
    simp [children]
  rw [principalProfile, replace_old]
  by_cases present : Sum.inr x ∈ S
  · have c : children S ∩ insert x I = insert x (children S ∩ I) := by
      ext y
      by_cases h : y = x <;> simp [h, children, present]
    have fresh' : x ∉ children S ∩ I := fun h ↦ fresh (Finset.mem_inter.mp h).2
    rw [if_pos ((replace_new x S).mpr present)]
    simp only [intermediate, groupInsert, childInsert, groupErased, childErased, c]
    rw [anchored_step r color _ _ x fresh', Nat.cast_min, Nat.cast_add, Nat.cast_one]
  · have c : children S ∩ insert x I = children S ∩ I := by
      ext y
      by_cases h : y = x <;> simp [h, children, present]
    rw [if_neg (fun h ↦ present ((replace_new x S).mp h))]
    simp [intermediate, groupErased, childErased, c]

private theorem intermediate_entropy (r : Finset G → ℕ) (color : P → G) (mon : Monotone r)
    (good : EntropyApproximable (fun J ↦ (r J : ℝ))) (I : Finset P) :
    EntropyApproximable (fun S ↦ (intermediate r color I S : ℝ)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    -- Use a constant observation for every inactive participant.
    intro ε he
    obtain ⟨scale, D, hs, near⟩ := good ε he
    let lifted : ObservationLaw (G ⊕ P) :=
      { Row := D.Row
        finiteRow := D.finiteRow
        law := D.law
        Alphabet := fun
          | Sum.inl g => D.Alphabet g
          | Sum.inr _ => Unit
        finiteAlphabet := fun
          | Sum.inl g => D.finiteAlphabet g
          | Sum.inr _ => inferInstance
        eqAlphabet := fun
          | Sum.inl g => D.eqAlphabet g
          | Sum.inr _ => inferInstance
        coordinate := fun
          | Sum.inl g => D.coordinate g
          | Sum.inr _ => fun _ ↦ () }
    have same (S : Finset (G ⊕ P)) : lifted.profile S = D.profile (groups S) := by
      letI (i : G ⊕ P) : Fintype (lifted.Alphabet i) := lifted.finiteAlphabet i
      letI (i : G ⊕ P) : DecidableEq (lifted.Alphabet i) := lifted.eqAlphabet i
      letI : Fintype lifted.Row := lifted.finiteRow
      let emit (v : (i : groups S) → D.Alphabet i.val) (i : S) : lifted.Alphabet i.val :=
        match eq : i.val with
        | Sum.inl g => v ⟨g, by simp [groups, ← eq, i.property]⟩
        | Sum.inr _ => ()
      let embed : ((i : groups S) → D.Alphabet i.val) ↪ ((i : S) → lifted.Alphabet i.val) :=
        ⟨emit, fun x y eq ↦ by
          funext i
          have mem : Sum.inl i.val ∈ S := by simpa [groups] using i.property
          exact congrFun eq ⟨_,mem⟩⟩
      have h : lifted.restrict S = embed ∘ D.restrict (groups S) := by
        funext row ⟨i,hi⟩
        cases i <;> rfl
      change entropy (margin (lifted.restrict S) D.law.prob) = _
      rw [h]
      exact entropy_margin_embedding _ embed _
    refine ⟨scale, lifted, hs, fun S ↦ ?_⟩
    change |lifted.profile S / scale - (intermediate r color ∅ S : ℝ)| < ε
    rw [same, intermediate_empty r color mon]
    exact near _
  | @insert x I hx ih =>
    have next := (ih.principal (Sum.inl (color x)) 1 zero_le_one).reindex (replace x)
    simpa only [intermediate_step r color I x hx] using next

theorem EntropyApproximable.free_expansion (r : Finset G → ℕ) (color : P → G)
    (mon : Monotone r) (good : EntropyApproximable (fun J ↦ (r J : ℝ))) :
    EntropyApproximable (fun S ↦ (expansionRank color r S : ℝ)) := by
  classical
  have e := (intermediate_entropy r color mon good Finset.univ).reindex (Sum.inr : P → G ⊕ P)
  have same (S : Finset P) :
      intermediate r color Finset.univ (S.image (Sum.inr : P → G ⊕ P)) = expansionRank color r S := by
    have g : groups (S.image (Sum.inr : P → G ⊕ P)) = ∅ := by ext; simp [groups]
    have c : children (S.image (Sum.inr : P → G ⊕ P)) = S := by ext; simp [children]
    rw [intermediate, g, c, Finset.inter_univ]
    apply le_antisymm
    · obtain ⟨J,hJ⟩ := expansionRank_attained color r S
      exact (anchored_le r color ∅ J S (Finset.empty_subset _)).trans_eq hJ
    · obtain ⟨J,_,eq⟩ := anchored_attains r color ∅ S
      exact (expansionRank_le color r S J).trans_eq eq
  simpa only [same] using e

#print axioms EntropyApproximable.free_expansion
end CsirmazAudit
