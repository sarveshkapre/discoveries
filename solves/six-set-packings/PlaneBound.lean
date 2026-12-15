import PackingBound

namespace SixPointPacking

private theorem ordered_pair_budget {α ι : Type*} [DecidableEq α]
    (indices : Finset ι) (parts : ι → Finset α) (points : Finset α)
    (contained : ∀ i ∈ indices, parts i ⊆ points)
    (overlaps : ∀ i j, i ≠ j → ((parts i) ∩ (parts j)).card ≤ 1) :
    ∑ i ∈ indices, (parts i).offDiag.card ≤ points.offDiag.card := by
  classical
  have disj : (indices : Set ι).PairwiseDisjoint (fun i => (parts i).offDiag) := by
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro p hi hj
    obtain ⟨hi₁,hi₂,hne⟩ := Finset.mem_offDiag.mp hi
    obtain ⟨hj₁,hj₂,_⟩ := Finset.mem_offDiag.mp hj
    exact hne (Finset.card_le_one.mp (overlaps i j h) _ (Finset.mem_inter.mpr ⟨hi₁,hj₁⟩)
      _ (Finset.mem_inter.mpr ⟨hi₂,hj₂⟩))
  rw [← Finset.card_biUnion disj]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
  exact Finset.offDiag_mono (contained i hi) hp

private theorem local_bound (s k : ℕ) (budget : 30*k ≤ s*s-s) :
    12*k+4*s ≤ s*s-s+6 := by
  by_cases hs : s < 6
  · interval_cases s <;> omega
  · have hs2 : s ≤ s*s := by nlinarith
    have h : 0 ≤ ((s:ℤ)-6)*(3*(s:ℤ)-5) := mul_nonneg (by omega) (by omega)
    zify [hs2] at budget ⊢
    nlinarith

private theorem second_local_bound (s k : ℕ) (budget : 30*k ≤ s*s-s) :
    20*k+2*s ≤ s*s-s+2 := by
  by_cases hs : s < 6
  · interval_cases s <;> omega
  · have hs2 : s ≤ s*s := by nlinarith
    have h : 0 ≤ ((s:ℤ)-6)*((s:ℤ)-1) := mul_nonneg (by omega) (by omega)
    zify [hs2] at budget ⊢
    nlinarith

private theorem sum_line_bounds {K M C n b l r : ℕ}
    (scalar : ∀ s k : ℕ, 30*k ≤ s*s-s → K*k+M*s ≤ s*s-s+C) (P : Packing n b) (lines : Fin l → Finset (Fin n))
    (assign : Fin b → Fin l) (sub : ∀ j, P.block j ⊆ lines (assign j))
    (lin : ∀ i j, i ≠ j → ((lines i) ∩ (lines j)).card ≤ 1)
    (rep : ∀ x, (Finset.univ.filter (fun i => x ∈ lines i)).card = r) :
    K*b+M*(n*r) ≤ n*n-n+l*C := by
  classical
  let fiber (i : Fin l) := Finset.univ.filter (fun j => assign j = i)
  have lineBudget (i : Fin l) := ordered_pair_budget (fiber i) P.block (lines i)
    (by intro j hj; have e := (Finset.mem_filter.mp hj).2; simpa [e] using sub j) P.overlaps
  have localB (i : Fin l) : K*(fiber i).card + M*(lines i).card ≤ (lines i).offDiag.card + C := by
    rw [Finset.offDiag_card]
    apply scalar
    simpa [Finset.offDiag_card,P.card_block,Nat.mul_comm] using lineBudget i
  have sumB := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localB i)
  have globalB := ordered_pair_budget Finset.univ lines Finset.univ
    (fun _ _ => Finset.subset_univ _) lin
  have fiberSum : (∑ i, (fiber i).card) = b := by
    have h := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
      (f:=assign) (fun _ _ => Finset.mem_univ _)
    simpa [fiber] using h.symm
  have incidence : (∑ i,(lines i).card) = n*r := by
    let rel (i : Fin l) (x : Fin n) := x ∈ lines i
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s:=Finset.univ) (t:=Finset.univ) rel
    have row (i : Fin l) : Finset.univ.bipartiteAbove rel i = lines i := by
      ext x; simp [rel]
    simpa [row,Finset.bipartiteBelow,rel,rep] using h
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,fiberSum,incidence,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sumB
  rw [Finset.offDiag_card,Finset.card_univ,Fintype.card_fin] at globalB
  omega

/-- The lines may each host any number of blocks. Only their incidences on the
    chosen points matter. Every point lies on r lines and two lines meet at most once. -/
theorem host_bound {n b l r : ℕ} (P : Packing n b) (lines : Fin l → Finset (Fin n))
    (assign : Fin b → Fin l) (sub : ∀ j, P.block j ⊆ lines (assign j))
    (lin : ∀ i j, i ≠ j → ((lines i) ∩ (lines j)).card ≤ 1)
    (rep : ∀ x, (Finset.univ.filter (fun i => x ∈ lines i)).card = r) :
    12*b+4*(n*r) ≤ n*n-n+6*l :=
  by simpa [Nat.mul_comm l 6] using sum_line_bounds local_bound P lines assign sub lin rep

theorem second_host_bound {n b l r : ℕ} (P : Packing n b) (lines : Fin l → Finset (Fin n))
    (assign : Fin b → Fin l) (sub : ∀ j, P.block j ⊆ lines (assign j))
    (lin : ∀ i j, i ≠ j → ((lines i) ∩ (lines j)).card ≤ 1)
    (rep : ∀ x, (Finset.univ.filter (fun i => x ∈ lines i)).card = r) :
    20*b+2*(n*r) ≤ n*n-n+2*l :=
  by simpa [Nat.mul_comm l 2] using sum_line_bounds second_local_bound P lines assign sub lin rep

/-- In a projective plane of order eleven, even allowing several collinear
    six-blocks per line, 56 selected points support at most 99 such blocks. -/
theorem no_plane11_56 {b : ℕ} (P : Packing 56 b) (lines : Fin 133 → Finset (Fin 56))
    (assign : Fin b → Fin 133) (sub : ∀ j, P.block j ⊆ lines (assign j))
    (lin : ∀ i j, i ≠ j → ((lines i) ∩ (lines j)).card ≤ 1)
    (rep : ∀ x, (Finset.univ.filter (fun i => x ∈ lines i)).card = 12) : b ≤ 99 := by
  have h := host_bound P lines assign sub lin rep
  omega

private theorem parameter_range (n q : ℕ)
    (range : (n = 56 ∧ 11 ≤ q ∧ q ≤ 43) ∨
             (n = 57 ∧ 12 ≤ q ∧ q ≤ 43) ∨
             (n = 58 ∧ 13 ≤ q ∧ q ≤ 43)) :
    ¬ (12*100+4*(n*(q+1)) ≤ n*n-n+6*(q*q+q+1) ∧
       20*100+2*(n*(q+1)) ≤ n*n-n+2*(q*q+q+1)) := by
  rcases range with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ <;>
    interval_cases q <;> decide

/-- Orders for which the two incidence inequalities rule out 100 collinear blocks. -/
theorem finite_plane_exclusion {n b q : ℕ} (P : Packing n b)
    (lines : Fin (q*q+q+1) → Finset (Fin n)) (assign : Fin b → Fin (q*q+q+1))
    (sub : ∀ j, P.block j ⊆ lines (assign j))
    (lin : ∀ i j, i ≠ j → ((lines i) ∩ (lines j)).card ≤ 1)
    (rep : ∀ x, (Finset.univ.filter (fun i => x ∈ lines i)).card = q+1)
    (range : (n = 56 ∧ 11 ≤ q ∧ q ≤ 43) ∨
             (n = 57 ∧ 12 ≤ q ∧ q ≤ 43) ∨
             (n = 58 ∧ 13 ≤ q ∧ q ≤ 43)) : b ≤ 99 := by
  have h := host_bound P lines assign sub lin rep
  have h' := second_host_bound P lines assign sub lin rep
  by_contra! contra
  apply parameter_range n q range
  exact ⟨le_trans (by omega) h, le_trans (by omega) h'⟩

end SixPointPacking

#print axioms SixPointPacking.host_bound
#print axioms SixPointPacking.no_plane11_56
#print axioms SixPointPacking.second_host_bound
#print axioms SixPointPacking.finite_plane_exclusion
