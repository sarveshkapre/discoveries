module

public import ProblemData

@[expose] public section

-- Sarvesh Kapre, 2026. Licensed under the Apache License, Version 2.0.
-- Lean 4.36 module port of a separately authored proof. The proposition replaces the reference to the upstream placeholder.

open Filter Topology Finset
open OMA.S_oeis_a364281

namespace KapreA364281
noncomputable section

/-- A cut in a gap lies one position after a point of Fin n. -/
def interior (n : ℕ) : Fin n ↪ Fin (n+2) where
  toFun i := ⟨1 + (i : ℕ), by omega⟩
  inj' := by intro a b h; apply Fin.ext; simpa [Fin.ext_iff] using h

theorem boundaries_insert_interior (n : ℕ) (c : CompositionAsSet (n+1)) :
    c.boundaries = insert 0 (insert (Fin.last (n+1))
      ((compositionAsSetEquiv (n+1) c).map (interior n))) := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_map]
  constructor
  · intro h
    by_cases h0 : i = 0
    · exact Or.inl h0
    by_cases hlast : i = Fin.last (n+1)
    · exact Or.inr (Or.inl hlast)
    have hiv0 : (i : ℕ) ≠ 0 := fun q => h0 (Fin.ext q)
    have hivlast : (i : ℕ) ≠ n+1 := fun q => hlast (Fin.ext q)
    let j : Fin n := ⟨(i : ℕ)-1, by omega⟩
    have hji : interior n j = i := by
      apply Fin.ext
      change 1 + ((i : ℕ) - 1) = (i : ℕ)
      omega
    refine Or.inr (Or.inr ⟨j, ?_, hji⟩)
    have inBound : interior n j ∈ c.boundaries := hji.symm ▸ h
    simp only [compositionAsSetEquiv, Equiv.coe_fn_mk, Set.mem_toFinset]
    exact inBound
  · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
    · exact c.zero_mem
    · exact c.getLast_mem
    · simp only [compositionAsSetEquiv, Equiv.coe_fn_mk, Set.mem_toFinset] at hj
      exact hj

theorem interior_card (n : ℕ) (c : CompositionAsSet (n+1)) :
    #(compositionAsSetEquiv (n+1) c) + 1 = c.length := by
  have h := c.card_boundaries_eq_succ_length
  rw [boundaries_insert_interior] at h
  have ht : Fin.last (n+1) ∉ (compositionAsSetEquiv (n+1) c).map (interior n) := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_map.1 h
    have eq := congrArg Fin.val he
    change 1 + (i : ℕ) = n+1 at eq
    omega
  have hz : (0 : Fin (n+2)) ∉ insert (Fin.last (n+1))
      ((compositionAsSetEquiv (n+1) c).map (interior n)) := by
    intro h
    rcases mem_insert.1 h with hlast | h
    · have eq := congrArg Fin.val hlast
      change 0 = n+1 at eq
      omega
    · obtain ⟨i, hi, he⟩ := mem_map.1 h
      have eq := congrArg Fin.val he
      change 1 + (i : ℕ) = 0 at eq
      omega
  rw [card_insert_of_notMem hz, card_insert_of_notMem ht, card_map] at h
  omega

theorem count_compositions (n k : ℕ) : Fintype.card (OfLength n k) = n.choose k := by
  let e := (compositionEquiv (n+1)).trans (compositionAsSetEquiv (n+1))
  let e' : OfLength n k ≃ {s : Finset (Fin n) // s.card = k} := by
    apply Equiv.subtypeEquiv e
    intro c
    have h := interior_card n c.toCompositionAsSet
    change c.length = k + 1 ↔ (e c).card = k
    change #(e c) + 1 = c.toCompositionAsSet.length at h
    rw [Composition.toCompositionAsSet_length] at h
    omega
  calc
    _ = Fintype.card {s : Finset (Fin n) // s.card = k} := Fintype.card_congr e'
    _ = n.choose k := by simp

/-- Merge equal parts at i<j by doubling the former and deleting the latter. -/
def mergeList (l : List ℕ) (i j : ℕ) (hi : i < l.length) : List ℕ :=
  (l.eraseIdx j).set i (2 * l[i])

theorem mergeList_length (l : List ℕ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    (mergeList l i j hi).length = l.length - 1 := by
  simp [mergeList, List.length_eraseIdx_of_lt hj]

theorem mergeList_sum {l : List ℕ} {i j : ℕ} (hij : i < j)
    (hi : i < l.length) (hj : j < l.length) (eq : l[i] = l[j]) :
    (mergeList l i j hi).sum = l.sum := by
  have hi' : i < (l.eraseIdx j).length := by
    rw [List.length_eraseIdx_of_lt hj]; omega
  have eqi := List.getElem_eraseIdx_of_lt hi' hij
  have htotal := (List.getElem_cons_eraseIdx_perm hj).sum_eq
  have hmid := (List.getElem_cons_eraseIdx_perm hi').sum_eq
  have hnew := (List.set_perm_cons_eraseIdx hi' (2*l[i])).sum_eq
  simp only [List.sum_cons] at htotal hmid hnew
  unfold mergeList
  rw [hnew]
  omega

theorem mergeList_pos {l : List ℕ} {i j : ℕ} (hi : i < l.length)
    (hp : ∀ a ∈ l, 0 < a) :
    ∀ a ∈ mergeList l i j hi, 0 < a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 ha
  have hb' : b < ((l.eraseIdx j).set i (2*l[i])).length := hb
  change 0 < ((l.eraseIdx j).set i (2*l[i]))[b]'hb'
  rw [List.getElem_set]
  split
  · have hq : 0 < l[i] := hp _ (List.getElem_mem ..)
    omega
  · exact hp _ (List.mem_of_mem_eraseIdx (List.getElem_mem ..))

theorem mergeList_injective {l r : List ℕ} {i j : ℕ}
    (hij : i < j) (hi : i < l.length) (hj : j < l.length)
    (hi' : i < r.length) (hj' : j < r.length)
    (left : l[i] = l[j]) (right : r[i] = r[j])
    (h : mergeList l i j hi = mergeList r i j hi') : l = r := by
  have eqLen : (l.eraseIdx j).length = (r.eraseIdx j).length := by
    simpa [mergeList] using congrArg List.length h
  have eqPart : l[i] = r[i] := by
    have a : i < (mergeList l i j hi).length := by
      rw [mergeList_length l i j hi hj]; omega
    have b : i < (mergeList r i j hi').length := by
      rw [mergeList_length r i j hi' hj']; omega
    have e : (mergeList l i j hi)[i] = (mergeList r i j hi')[i] := by
      have opt := congrArg (fun z : List ℕ => z[i]?) h
      rw [List.getElem?_eq_getElem a, List.getElem?_eq_getElem b] at opt
      exact Option.some.inj opt
    simp [mergeList] at e
    omega
  have rest : l.eraseIdx j = r.eraseIdx j := by
    apply List.ext_getElem eqLen
    intro b hb hc
    by_cases z : i = b
    · subst b
      rwa [List.getElem_eraseIdx_of_lt hb hij, List.getElem_eraseIdx_of_lt hc hij]
    · have hb' : b < (mergeList l i j hi).length := by simpa [mergeList] using hb
      have hc' : b < (mergeList r i j hi').length := by simpa [mergeList] using hc
      have e : (mergeList l i j hi)[b] = (mergeList r i j hi')[b] := by
        have opt := congrArg (fun z : List ℕ => z[b]?) h
        rw [List.getElem?_eq_getElem hb', List.getElem?_eq_getElem hc'] at opt
        exact Option.some.inj opt
      simpa [mergeList, List.getElem_set, z] using e
  rw [← List.insertIdx_eraseIdx_getElem hj, ← List.insertIdx_eraseIdx_getElem hj', rest,
    ← left, ← right, eqPart]

theorem distinctCount_le (n k : ℕ) : distinctCount n k ≤ n.choose k := by
  rw [distinctCount, allDistinct, ← count_compositions, ← card_univ]
  exact card_filter_le _ _

theorem distinctCount_zero (n : ℕ) : distinctCount n 0 = 1 := by
  unfold distinctCount allDistinct
  have inj (c : OfLength n 0) : Function.Injective (partValue c) := by
    intro i j _
    apply Fin.ext
    omega
  simp [inj, count_compositions]

open Classical in
def repeated (n k : ℕ) (ij : Fin (k+2) × Fin (k+2)) : Finset (OfLength n (k+1)) :=
  univ.filter fun c => ij.1 < ij.2 ∧ partValue c ij.1 = partValue c ij.2

theorem repeated_le (n k : ℕ) (ij : Fin (k+2) × Fin (k+2)) :
    #(repeated n k ij) ≤ n.choose k := by
  classical
  rw [← count_compositions]
  let merged : repeated n k ij → OfLength n k := fun c => by
    let l := c.val.val.blocks
    have hL : l.length = k+2 := c.val.val.blocks_length.trans c.val.property
    have h := (mem_filter.1 c.property).2
    have hi : ij.1.val < l.length := by rw [hL]; exact ij.1.isLt
    have hj : ij.2.val < l.length := by rw [hL]; exact ij.2.isLt
    have he : l[ij.1.val] = l[ij.2.val] := h.2
    have len := mergeList_length l ij.1.val ij.2.val hi hj
    have sm := mergeList_sum h.1 hi hj he
    refine ⟨⟨mergeList l ij.1.val ij.2.val hi, ?_, ?_⟩, ?_⟩
    · exact fun ha => mergeList_pos hi (fun t ht => c.val.val.blocks_pos ht) _ ha
    · exact sm.trans c.val.val.blocks_sum
    · change (mergeList l ij.1.val ij.2.val hi).length = k+1
      omega
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective merged ?_
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply Composition.ext
  have ha := (mem_filter.1 a.property).2
  have hb := (mem_filter.1 b.property).2
  apply mergeList_injective ha.1 (hi := by rw [a.val.val.blocks_length, a.val.property]; exact ij.1.isLt)
    (hj := by rw [a.val.val.blocks_length, a.val.property]; exact ij.2.isLt)
    (hi' := by rw [b.val.val.blocks_length, b.val.property]; exact ij.1.isLt)
    (hj' := by rw [b.val.val.blocks_length, b.val.property]; exact ij.2.isLt)
    ha.2 hb.2
  exact congrArg (fun c : OfLength n k => c.val.blocks) hab

theorem distinctCount_loss (n k : ℕ) :
    n.choose (k+1) ≤ distinctCount n (k+1) + (k+2)^2 * n.choose k := by
  classical
  let s : Finset (OfLength n (k+1)) := univ
  let bad := s.filter fun c => ¬ Function.Injective (partValue c)
  have badSubset : bad ⊆ (univ : Finset (Fin (k+2) × Fin (k+2))).biUnion (repeated n k) := by
    intro c hc
    have h := (mem_filter.1 hc).2
    have exhibit : ∃ i j, partValue c i = partValue c j ∧ i ≠ j := by
      simpa only [Function.Injective, not_forall, Classical.not_imp, exists_prop] using h
    obtain ⟨i, j, he, hn⟩ := exhibit
    rw [mem_biUnion]
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact ⟨(i,j), mem_univ _, mem_filter.2 ⟨mem_univ _, hl, he⟩⟩
    · exact ⟨(j,i), mem_univ _, mem_filter.2 ⟨mem_univ _, hl, he.symm⟩⟩
  have hb : #bad ≤ (k+2)^2 * n.choose k := calc
    _ ≤ #((univ : Finset (Fin (k+2) × Fin (k+2))).biUnion (repeated n k)) :=
      card_le_card badSubset
    _ ≤ ∑ ij : Fin (k+2) × Fin (k+2), #(repeated n k ij) := card_biUnion_le
    _ ≤ ∑ _ij : Fin (k+2) × Fin (k+2), n.choose k :=
      sum_le_sum fun ij _ => repeated_le n k ij
    _ = _ := by simp [pow_two]
  have hd : distinctCount n (k+1) + #bad = n.choose (k+1) := by
    rw [distinctCount, allDistinct]
    change #(s.filter fun c => Function.Injective (partValue c)) + #bad = n.choose (k+1)
    calc
      _ = #s := card_filter_add_card_filter_not _
      _ = _ := by simp [s, count_compositions]
  omega


def weight (k : ℕ) : ℝ := (k.factorial : ℝ)⁻¹

def fraction (D : ℕ → ℕ → ℕ) (n k : ℕ) : ℝ :=
  (D n k : ℝ) / n.choose k

theorem fraction_nonneg (D : ℕ → ℕ → ℕ) (n k : ℕ) :
    0 ≤ fraction D n k := by unfold fraction; positivity

theorem fraction_le_one (D : ℕ → ℕ → ℕ) (upper : ∀ n k, D n k ≤ n.choose k) (n k : ℕ) :
    fraction D n k ≤ 1 := by
  unfold fraction
  by_cases h : n.choose k = 0
  · simp [h]
  · have hp : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [div_le_iff₀ hp, one_mul]
    exact_mod_cast upper n k

theorem fraction_tendsto_one (D : ℕ → ℕ → ℕ)
    (upper : ∀ n k, D n k ≤ n.choose k)
    (loss : ∀ n k, n.choose (k+1) ≤ D n (k+1) + (k+2)^2 * n.choose k)
    (zero : ∀ n, D n 0 = 1) (k : ℕ) :
    Tendsto (fun n => fraction D n k) atTop (𝓝 1) := by
  by_cases hz : k = 0
  · subst k
    simp [fraction, zero]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have denominator : Tendsto (fun n : ℕ => (n : ℝ) - j) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have error : Tendsto (fun n : ℕ => ((j+2 : ℕ)^2 : ℝ) * ((j : ℝ)+1) /
      ((n : ℝ) - j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop denominator
  have lower : Tendsto (fun n : ℕ => 1 -
      ((j+2 : ℕ)^2 : ℝ) * ((j : ℝ)+1) / ((n : ℝ) - j)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub error
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (j+1)] with n hn
    have hchoose : 0 < (n.choose (j+1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hdiff : 0 < (n : ℝ) - j := sub_pos.mpr (by exact_mod_cast (show j < n by omega))
    have eq : (n.choose (j+1) : ℝ) * ((j : ℝ)+1) =
        (n.choose j : ℝ) * ((n : ℝ)-j) := by
      have e := Nat.choose_succ_right_eq n j
      rw [← Nat.cast_sub (show j ≤ n by omega)]
      exact_mod_cast e
    have hratio : (n.choose j : ℝ) / n.choose (j+1) =
        ((j : ℝ)+1) / ((n : ℝ)-j) := by
      apply (div_eq_div_iff hchoose.ne' hdiff.ne').2
      nlinarith
    have h := loss n j
    have hc : (n.choose (j+1) : ℝ) ≤ (D n (j+1) : ℝ) +
        ((j+2 : ℕ)^2 : ℝ) * n.choose j := by exact_mod_cast h
    have hd := (div_le_div_iff_of_pos_right hchoose).2 hc
    rw [div_self hchoose.ne', add_div, mul_div_assoc, hratio] at hd
    rw [← mul_div_assoc] at hd
    change 1 - ((j+2 : ℕ)^2 : ℝ) * ((j : ℝ)+1) / ((n : ℝ)-j)
      ≤ (D n (j+1) : ℝ) / n.choose (j+1)
    linarith
  · exact Eventually.of_forall fun n => fraction_le_one D upper n _

theorem exp_hasSum : HasSum weight (Real.exp 1) := by
  change HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹) (Real.exp 1)
  have hs : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹) := by
    simpa only [one_pow, one_div] using Real.summable_pow_div_factorial (1 : ℝ)
  convert hs.hasSum using 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp [one_div]

theorem weighted_tendsto_exp (D : ℕ → ℕ → ℕ)
    (upper : ∀ n k, D n k ≤ n.choose k)
    (loss : ∀ n k, n.choose (k+1) ≤ D n (k+1) + (k+2)^2 * n.choose k)
    (zero : ∀ n, D n 0 = 1) :
    Tendsto (fun n => ∑ k ∈ range (n+1), weight k * fraction D n k)
      atTop (𝓝 (Real.exp 1)) := by
  have hterm (k : ℕ) : Tendsto (fun n => weight k * fraction D n k) atTop (𝓝 (weight k)) := by
    simpa using tendsto_const_nhds (x := weight k) |>.mul (fraction_tendsto_one D upper loss zero k)
  have h := tendsto_tsum_of_dominated_convergence exp_hasSum.summable hterm
    (Eventually.of_forall fun n k => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact mul_le_of_le_one_right (by unfold weight; positivity)
          (fraction_le_one D upper n k)
      · exact mul_nonneg (by unfold weight; positivity) (fraction_nonneg D n k))
  rw [exp_hasSum.tsum_eq] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  apply tsum_eq_sum
  intro k hk
  unfold fraction
  have hn : n < k := by simpa using hk
  simp [Nat.choose_eq_zero_of_lt hn]


theorem normalized_eq (n : ℕ) :
    (cycleCount n : ℝ) / n.factorial =
      ∑ k ∈ range (n+1), weight k * fraction distinctCount n k := by
  rw [cycleCount, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hg : (n.factorial : ℝ) ≠ 0 := by positivity
  have h : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  simp only [Nat.cast_mul, weight, fraction]
  field_simp
  linear_combination (distinctCount n k : ℝ) * h

/-- A364281(n+1)/n! converges to e. -/
theorem a364281 :
    Tendsto (fun n : ℕ => (cycleCount n : ℝ) / n.factorial) atTop (𝓝 (Real.exp 1)) := by
  simpa only [normalized_eq] using
    weighted_tendsto_exp distinctCount distinctCount_le distinctCount_loss distinctCount_zero

end
end KapreA364281

theorem OMA.solution : OMA.S_oeis_a364281.RegistryClaim := by
  exact KapreA364281.a364281
