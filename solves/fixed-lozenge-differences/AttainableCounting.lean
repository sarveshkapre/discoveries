import PackedCertificate

namespace OMA.Lozenge.Attainable

open Finset

variable {α : Type*} [LinearOrder α]

abbrev Edge (α : Type*) := α ×ₗ α

def ends (e : Edge α) : Finset α := {(ofLex e).1, (ofLex e).2}

private theorem ends_subset_of_mem {e : Edge α} {s : Finset α}
    (h₁ : (ofLex e).1 ∈ s) (h₂ : (ofLex e).2 ∈ s) : ends e ⊆ s :=
  insert_subset h₁ (singleton_subset_iff.mpr h₂)

def internal (E : Finset (Edge α)) (s : Finset α) : Finset (Edge α) :=
  E.filter (fun e => ends e ⊆ s)

def earlier (E : Finset (Edge α)) (e : Edge α) : Finset (Edge α) :=
  E.filter (· < e)

def blocked (E : Finset (Edge α)) (e : Edge α) : Finset α :=
  ends e ∪ ((earlier E e).filter (fun f => ¬ Disjoint (ends e) (ends f))).biUnion ends

def good (E : Finset (Edge α)) (s : Finset α) (r : ℕ) : Finset (Finset α) :=
  (s.powersetCard r).filter (fun t => internal E t = ∅)

private theorem mem_internal {E : Finset (Edge α)} {s : Finset α} {e : Edge α} :
    e ∈ internal E s ↔ e ∈ E ∧ ends e ⊆ s := mem_filter

private theorem mem_earlier {E : Finset (Edge α)} {e f : Edge α} :
    f ∈ earlier E e ↔ f ∈ E ∧ f < e := mem_filter

private theorem no_internal {E : Finset (Edge α)} {s : Finset α} :
    internal E s = ∅ ↔ ∀ e ∈ E, ¬ ends e ⊆ s := by
  simp [eq_empty_iff_forall_notMem, mem_internal]

private theorem mem_good {E : Finset (Edge α)} {s t : Finset α} {r : ℕ} :
    t ∈ good E s r ↔ t ⊆ s ∧ t.card = r ∧ ∀ e ∈ E, ¬ ends e ⊆ t := by
  simp only [good, mem_filter, mem_powersetCard, no_internal, and_assoc]

private theorem ends_subset_blocked (E : Finset (Edge α)) (e : Edge α) :
    ends e ⊆ blocked E e := subset_union_left

private theorem flags_subset_blocked {E : Finset (Edge α)} {e f : Edge α}
    (hf : f ∈ earlier E e) (hD : ¬ Disjoint (ends e) (ends f)) : ends f ⊆ blocked E e := by
  intro x hx
  exact mem_union_right _ (mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨hf,hD⟩, hx⟩)

private theorem ends_sub_pair {e : Edge α} {a b : α} (h : a ∈ ends e) (h' : b ∈ ends e)
    (hne : a ≠ b) : ends e ⊆ {a,b} := by
  unfold ends at *
  simp only [mem_insert, mem_singleton] at h h'
  rcases h with ha | ha <;> rcases h' with hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · simp [ha, hb]
  · simp [ha, hb, pair_comm]
  · exact (hne (ha.trans hb.symm)).elim

private theorem ends_card (e : Edge α) (he : (ofLex e).1 < (ofLex e).2) : (ends e).card = 2 :=
  card_pair_eq_two_iff.mpr he.ne

private theorem ends_injective {e f : Edge α} (he : (ofLex e).1 < (ofLex e).2)
    (hf : (ofLex f).1 < (ofLex f).2) (h : ends e = ends f) : e = f := by
  have h₁ : (ofLex e).1 ∈ ends f := h ▸ by simp [ends]
  have h₂ : (ofLex e).2 ∈ ends f := h ▸ by simp [ends]
  simp only [ends, mem_insert, mem_singleton] at h₁ h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (he.ne (h₁.trans h₂.symm)).elim
  · exact ofLex.injective (Prod.ext h₁ h₂)
  · exact (lt_asymm (h₁ ▸ h₂ ▸ he) hf).elim
  · exact (he.ne (h₁.trans h₂.symm)).elim

private theorem no_earlier_union {E : Finset (Edge α)} {e : Edge α} {t : Finset α}
    (hE : ∀ f ∈ E, (ofLex f).1 < (ofLex f).2) (he : e ∈ E)
    (hT : Disjoint t (blocked E e))
    (hgood : ∀ f ∈ earlier E e, ¬ ends f ⊆ t) :
    ∀ f ∈ earlier E e, ¬ ends f ⊆ ends e ∪ t := by
  intro f hf hsub
  by_cases hD : Disjoint (ends e) (ends f)
  · apply hgood f hf
    intro x hx
    exact (mem_union.mp (hsub hx)).resolve_left (disjoint_left.mp hD.symm hx)
  · have hB := flags_subset_blocked hf hD
    have hsub' : ends f ⊆ ends e := by
      intro x hx
      exact (mem_union.mp (hsub hx)).resolve_right (disjoint_left.mp hT.symm (hB hx))
    obtain ⟨hfE,hlt⟩ := mem_earlier.mp hf
    have hcards : (ends e).card ≤ (ends f).card := by
      rw [ends_card _ (hE e he), ends_card _ (hE f hfE)]
    exact hlt.ne (ends_injective (hE f hfE) (hE e he) (eq_of_subset_of_card_le hsub' hcards))

private theorem min_union_allowed {E : Finset (Edge α)} {s u : Finset α} {e : Edge α}
    (hS : u ⊆ s) (he : ends e ⊆ u)
    (hmin : ∀ f ∈ earlier E e, ¬ ends f ⊆ u) : u \ ends e ⊆ s \ blocked E e := by
  intro x hx
  obtain ⟨hxu,hxe⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hS hxu, fun hB => ?_⟩
  rcases mem_union.mp hB with h | h
  · exact hxe h
  · obtain ⟨f,hf,hxf⟩ := mem_biUnion.mp h
    obtain ⟨hf,hD⟩ := mem_filter.mp hf
    obtain ⟨y,hye,hyf⟩ := not_disjoint_iff.mp hD
    have hpair := ends_sub_pair hxf hyf (fun hxye => hxe (hxye.symm ▸ hye))
    exact hmin f hf (hpair.trans (insert_subset hxu (singleton_subset_iff.mpr (he hye))))

/-- Each bad set is classified by its first conflicting pair. -/
theorem count_step (E : Finset (Edge α)) (s : Finset α) (r : ℕ)
    (hE : ∀ f ∈ E, (ofLex f).1 < (ofLex f).2) :
    (good E s (r+2)).card +
      ∑ e ∈ internal E s, (good (earlier E e) (s \ blocked E e) r).card = s.card.choose (r+2) := by
  let bad := (s.powersetCard (r+2)).filter (fun t => internal E t ≠ ∅)
  have hsplit := card_filter_add_card_filter_not (s := s.powersetCard (r+2))
    (p := fun t => internal E t = ∅)
  rw [card_powersetCard] at hsplit
  change (good E s (r+2)).card + bad.card = _ at hsplit
  rw [← hsplit]
  congr 1
  rw [← card_sigma]
  let assemble (p : Σ _ : Edge α, Finset α) := ends p.1 ∪ p.2
  have valid (p : Σ _ : Edge α, Finset α)
      (hp : p ∈ (internal E s).sigma fun e => good (earlier E e) (s \ blocked E e) r) :
      p.1 ∈ E ∧ ends p.1 ⊆ assemble p ∧ assemble p ⊆ s ∧ (assemble p).card = r+2 ∧
        ∀ f ∈ earlier E p.1, ¬ ends f ⊆ assemble p := by
    obtain ⟨he, ht⟩ := mem_sigma.mp hp
    obtain ⟨he, hes⟩ := mem_internal.mp he
    obtain ⟨ht, hcard, hgood⟩ := mem_good.mp ht
    have hDis : Disjoint p.2 (blocked E p.1) := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (ht hx)).2
    have hDis' := hDis.symm.mono_left (ends_subset_blocked E p.1)
    refine ⟨he, subset_union_left, union_subset hes (ht.trans sdiff_subset), ?_, no_earlier_union hE he hDis hgood⟩
    dsimp [assemble]
    rw [card_union_of_disjoint hDis', ends_card _ (hE _ he), hcard, Nat.add_comm]
  apply card_bij (fun p _ => assemble p)
  · intro p hp
    obtain ⟨hpE,hEnd,hsub,hcard,_⟩ := valid p hp
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub,hcard⟩,
      nonempty_iff_ne_empty.mp ⟨p.1,mem_internal.mpr ⟨hpE,hEnd⟩⟩⟩
  · intro p hp q hq hEq
    obtain ⟨hpE,hpEnd,_,_,hpMin⟩ := valid p hp
    obtain ⟨hqE,hqEnd,_,_,hqMin⟩ := valid q hq
    have hFront : p.1 = q.1 := by
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · exact (hqMin p.1 (mem_earlier.mpr ⟨hpE,h⟩) (hEq ▸ hpEnd)).elim
      · exact h
      · exact (hpMin q.1 (mem_earlier.mpr ⟨hqE,h⟩) (hEq.symm ▸ hqEnd)).elim
    have recovery (s' : Σ _ : Edge α, Finset α)
        (hs' : s' ∈ (internal E s).sigma fun e => good (earlier E e) (s \ blocked E e) r) :
        assemble s' \ ends s'.1 = s'.2 := by
      have hsub := (mem_good.mp (mem_sigma.mp hs').2).1
      dsimp [assemble]
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint]
      exact disjoint_left.mpr fun x hx hEnd => (mem_sdiff.mp (hsub hx)).2 (ends_subset_blocked E s'.1 hEnd)
    exact Sigma.ext hFront (heq_of_eq ((recovery p hp).symm.trans (by rw [hEq, hFront, recovery q hq])))
  · intro u hu
    obtain ⟨hU,hbad⟩ := mem_filter.mp hu
    obtain ⟨hus,hcard⟩ := mem_powersetCard.mp hU
    have hne := nonempty_iff_ne_empty.mpr hbad
    let e := (internal E u).min' hne
    have he := min'_mem (internal E u) hne
    obtain ⟨heE,heu⟩ := mem_internal.mp he
    have hmin : ∀ f ∈ earlier E e, ¬ ends f ⊆ u := by
      intro f hf hfU
      obtain ⟨hfE,hlt⟩ := mem_earlier.mp hf
      exact hlt.not_ge (min'_le _ _ (mem_internal.mpr ⟨hfE,hfU⟩))
    refine ⟨⟨e,u \ ends e⟩, mem_sigma.mpr ⟨mem_internal.mpr ⟨heE,heu.trans hus⟩, ?_⟩, ?_⟩
    · apply mem_good.mpr
      refine ⟨min_union_allowed hus heu hmin, ?_, fun f hf hft => hmin f hf (hft.trans sdiff_subset)⟩
      rw [card_sdiff_of_subset heu, hcard, ends_card _ (hE e heE), Nat.add_sub_cancel]
    · exact (union_comm _ _).trans (sdiff_union_of_subset heu)

private theorem good_one (E : Finset (Edge α)) (s : Finset α)
    (hE : ∀ f ∈ E, (ofLex f).1 < (ofLex f).2) :
    (good E s 1).card = s.card := by
  unfold good
  rw [filter_eq_self.mpr, card_powersetCard, Nat.choose_one_right]
  intro t ht
  apply no_internal.mpr
  intro e he hs
  have hcap := card_le_card hs
  rw [ends_card _ (hE e he), (mem_powersetCard.mp ht).2] at hcap
  omega

private theorem blocked_earlier (E : Finset (Edge α)) (e f : Edge α) (h : f < e) :
    blocked (earlier E e) f = blocked E f := by
  have hh : earlier (earlier E e) f = earlier E f := by
    ext g
    simp only [mem_earlier]
    exact ⟨fun ⟨⟨he, _⟩, hg⟩ => ⟨he,hg⟩, fun ⟨he,hg⟩ => ⟨⟨he,hg.trans h⟩,hg⟩⟩
  simp only [blocked, hh]

private theorem good_three (E : Finset (Edge α)) (s : Finset α)
    (hE : ∀ f ∈ E, (ofLex f).1 < (ofLex f).2) :
    (good E s 3).card = s.card.choose 3 -
      ∑ e ∈ internal E s, (s \ blocked E e).card := by
  have h := count_step E s 1 hE
  change (good E s 3).card + _ = s.card.choose 3 at h
  have hs : (∑ e ∈ internal E s, (good (earlier E e) (s \ blocked E e) 1).card) =
      ∑ e ∈ internal E s, (s \ blocked E e).card := by
    apply sum_congr rfl
    intro e _
    exact good_one _ _ (fun f hf => hE f (mem_earlier.mp hf).1)
  rw [hs] at h
  omega

private theorem internal_sdiff (E : Finset (Edge α)) (s t : Finset α) :
    internal E (s \ t) = (internal E s).filter (fun e => Disjoint (ends e) t) := by
  ext e
  simp only [mem_internal, mem_filter]
  constructor
  · rintro ⟨he,hs⟩
    exact ⟨⟨he, fun x hx => (mem_sdiff.mp (hs hx)).1⟩,
      disjoint_left.mpr fun x hx => (mem_sdiff.mp (hs hx)).2⟩
  · rintro ⟨⟨he,hs⟩, hD⟩
    exact ⟨he, fun x hx => mem_sdiff.mpr ⟨hs hx, disjoint_left.mp hD hx⟩⟩

/-- A sparse coefficient formula using only the local sets blocked by prior
edges. The vertex set contains every conflict endpoint. -/
theorem good_five (E : Finset (Edge α)) (s : Finset α)
    (hE : ∀ f ∈ E, (ofLex f).1 < (ofLex f).2)
    (hS : ∀ f ∈ E, ends f ⊆ s) :
    (good E s 5).card = s.card.choose 5 -
      ∑ e ∈ E,
        ((s.card - (blocked E e).card).choose 3 -
          ∑ f ∈ (earlier E e).filter (fun f => Disjoint (ends f) (blocked E e)),
            (s.card - (blocked E e ∪ blocked E f).card)) := by
  have hh (E' : Finset (Edge α)) (hsub : E' ⊆ E) : internal E' s = E' := by
    exact filter_eq_self.mpr (fun e he => hS e (hsub he))
  have hB (e : Edge α) (he : e ∈ E) : blocked E e ⊆ s := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hS e he hx
    · obtain ⟨f,hf,hx⟩ := mem_biUnion.mp hx
      exact hS f (mem_earlier.mp (mem_filter.mp hf).1).1 hx
  have h := count_step E s 3 hE
  change (good E s 5).card + _ = s.card.choose 5 at h
  rw [hh E (fun _ he => he)] at h
  have hs : (∑ e ∈ E, (good (earlier E e) (s \ blocked E e) 3).card) =
      ∑ e ∈ E,
        ((s.card - (blocked E e).card).choose 3 -
          ∑ f ∈ (earlier E e).filter (fun f => Disjoint (ends f) (blocked E e)),
            (s.card - (blocked E e ∪ blocked E f).card)) := by
    apply sum_congr rfl
    intro e he
    rw [good_three _ _ (fun f hf => hE f (mem_earlier.mp hf).1),
      card_sdiff_of_subset (hB e he), internal_sdiff,
      hh (earlier E e) (fun _ hf => (mem_earlier.mp hf).1)]
    congr 1
    apply sum_congr rfl
    intro f hf
    obtain ⟨hfE,hfe⟩ := mem_earlier.mp (mem_filter.mp hf).1
    rw [blocked_earlier E e f hfe, sdiff_sdiff]
    exact card_sdiff_of_subset (union_subset (hB e he) (hB f hfE))
  rw [hs] at h
  omega

def conflictEdges (s : Finset PackedScore) : Finset (Edge PackedScore) :=
  (sparseConflicts s).map toLex.toEmbedding

theorem mem_conflictEdges {s : Finset PackedScore} {e : Edge PackedScore} :
    e ∈ conflictEdges s ↔ (ofLex e).1 ∈ s ∧ (ofLex e).2 ∈ s ∧
      (ofLex e).1 < (ofLex e).2 ∧ ¬ packedCompatible (ofLex e).1 (ofLex e).2 := by
  change e ∈ (sparseConflicts s).map toLex.toEmbedding ↔ _
  rw [← conflictPairs_sparse]
  have h : e ∈ (Counting.conflictPairs packedCompatible s).map toLex.toEmbedding ↔
      ofLex e ∈ Counting.conflictPairs packedCompatible s := by
    constructor
    · rintro he
      obtain ⟨f,hf,rfl⟩ := mem_map.mp he
      exact hf
    · intro he
      exact mem_map.mpr ⟨ofLex e, he, toLex.apply_symm_apply e⟩
  rw [h]
  simp only [Counting.conflictPairs, mem_filter, mem_product, and_assoc]

theorem conflictEdges_order (s : Finset PackedScore) :
    ∀ f ∈ conflictEdges s, (ofLex f).1 < (ofLex f).2 :=
  fun _ h => (mem_conflictEdges.mp h).2.2.1

theorem conflictEdges_sub (s : Finset PackedScore) :
    ∀ f ∈ conflictEdges s, ends f ⊆ s := by
  intro f hf
  obtain ⟨hx,hy,_,_⟩ := mem_conflictEdges.mp hf
  exact ends_subset_of_mem hx hy

theorem good_conflictEdges (s : Finset PackedScore) (r : ℕ) :
    good (conflictEdges s) s r = Counting.goodSubsets packedCompatible s r := by
  ext t
  rw [mem_good, Counting.mem_goodSubsets]
  constructor
  · rintro ⟨ht,hcard,hE⟩
    refine ⟨ht,hcard,?_⟩
    intro a ha b hb hab
    by_contra hn
    rcases hab.lt_or_gt with h | h
    · have hmem : toLex (a,b) ∈ conflictEdges s :=
        mem_conflictEdges.mpr ⟨ht ha,ht hb,h,hn⟩
      exact hE _ hmem (ends_subset_of_mem ha hb)
    · have hmem : toLex (b,a) ∈ conflictEdges s :=
        mem_conflictEdges.mpr ⟨ht hb,ht ha,h,fun hc => hn (packedCompatible_swap hc)⟩
      exact hE _ hmem (ends_subset_of_mem hb ha)
  · rintro ⟨ht,hcard,hgood⟩
    refine ⟨ht,hcard,?_⟩
    intro e he hsub
    obtain ⟨_,_,hord,hn⟩ := mem_conflictEdges.mp he
    apply hn
    exact hgood _ (hsub (by simp [ends])) _ (hsub (by simp [ends])) hord.ne

theorem orbit_goodSets (n r : ℕ) :
    Fintype.card (OrbitSet n r) = (good (conflictEdges (candidatePacked n)) (candidatePacked n) r).card := by
  rw [good_conflictEdges, candidatePacked, goodSubsets_map_card (packedScore n) packedKey]
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine ⟨fun s => ⟨s.val, ?_⟩, fun s => ⟨s.val, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · refine Counting.mem_goodSubsets.mpr ⟨fun p hp => ?_, s.property.1, s.property.2.2⟩
    exact mem_filter.mpr ⟨mem_univ _, s.property.2.1 _ hp⟩
  · have h := Counting.mem_goodSubsets.mp s.property
    exact ⟨h.2.1, (fun p hp => (mem_filter.mp (h.1 hp)).2), h.2.2⟩

theorem tilings_modEq_good (n : ℕ) :
    tilings n 15 ≡ (good (conflictEdges (candidatePacked n)) (candidatePacked n) 5).card [MOD 3] := by
  rw [← orbit_goodSets]
  exact card_modEq_orbitSet n 5

abbrev Row (α : Type*) := Edge α × List α

private def sortSmall (s : Finset α) : List α :=
  Quot.liftOn s.val (List.insertionSort (· ≤ ·)) (by
    intro a b h
    rw [← List.mergeSort_eq_insertionSort, ← List.mergeSort_eq_insertionSort]
    exact congrArg (fun m : Multiset α => m.sort (· ≤ ·)) (Quot.sound h))

private theorem sortSmall_eq (s : Finset α) : sortSmall s = s.sort := by
  unfold sortSmall Finset.sort Multiset.sort
  exact Quot.inductionOn s.val fun l => (List.mergeSort_eq_insertionSort (· ≤ ·) l).symm

private def rowEmbedding (E : Finset (Edge α)) : Edge α ↪ Row α where
  toFun e := (e, sortSmall (blocked E e))
  inj' := fun _ _ h => congrArg Prod.fst h

private theorem rowEmbedding_fst (E : Finset (Edge α)) (e : Edge α) :
    (rowEmbedding E e).1 = e := rfl

private theorem rowEmbedding_snd (E : Finset (Edge α)) (e : Edge α) :
    (rowEmbedding E e).2.toFinset = blocked E e := by
  change (sortSmall (blocked E e)).toFinset = _
  rw [sortSmall_eq, sort_toFinset]

def blockedRows (E : Finset (Edge α)) : Finset (Row α) := E.map (rowEmbedding E)

def rowCost (n : ℕ) (rows : Finset (Row α)) (e : Row α) : ℕ :=
  let B := e.2.toFinset
  (n - B.card).descFactorial 3 / 6 -
    ∑ f ∈ rows.filter (fun f => f.1 < e.1 ∧ Disjoint (ends f.1) B),
      (n - (B ∪ f.2.toFinset).card)

def blockedRowCount (n : ℕ) (rows : Finset (Row α)) : ℕ :=
  n.descFactorial 5 / 120 - ∑ e ∈ rows, rowCost n rows e

theorem good_five_eq_rows (E : Finset (Edge α)) (s : Finset α)
    (hE : ∀ f ∈ E, (ofLex f).1 < (ofLex f).2)
    (hS : ∀ f ∈ E, ends f ⊆ s) :
    (good E s 5).card = blockedRowCount s.card (blockedRows E) := by
  rw [good_five E s hE hS]
  unfold blockedRowCount blockedRows
  simp only [sum_map, rowCost, rowEmbedding_fst, rowEmbedding_snd,
    filter_map, Function.comp_def]
  rw [Nat.choose_eq_descFactorial_div_factorial]
  congr 1
  apply sum_congr rfl
  intro e _
  simp only [earlier, filter_filter, Nat.choose_eq_descFactorial_div_factorial]
  rfl

theorem orbit_count_rows (n : ℕ) :
    Fintype.card (OrbitSet n 5) =
      blockedRowCount (candidatePacked n).card (blockedRows (conflictEdges (candidatePacked n))) := by
  rw [orbit_goodSets]
  exact good_five_eq_rows _ _ (conflictEdges_order _) (conflictEdges_sub _)

#print axioms good_five
#print axioms tilings_modEq_good
#print axioms orbit_count_rows

end OMA.Lozenge.Attainable
