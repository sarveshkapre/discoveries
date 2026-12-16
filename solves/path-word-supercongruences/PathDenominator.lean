import PathUnitSums
import Mathlib.Data.Fintype.Pi

namespace PathWordArithmetic

open Finset DeBruijnTernary.PrimeLocal
open scoped Classical

variable {p d : ℕ} [Fact p.Prime]

/-- All assignments in the finite cut box, including the two zero boundaries. -/
noncomputable def cutAssignments (d M : ℕ) : Finset (Fin (d+1) → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin (d+1) => range (M+1))).filter BoundaryZero

theorem mem_cutAssignments {M : ℕ} {k : Fin (d+1) → ℕ} :
    k ∈ cutAssignments d M ↔ BoundaryZero k ∧ ∀ e, k e ≤ M := by
  classical
  simp [cutAssignments, Fintype.mem_piFinset, and_comm]

/-- Raw coefficient of the unshifted denominator from the finite cut formula. -/
noncomputable def denominatorCount (N : Fin d → ℕ) (M : ℕ) : ℕ :=
  ∑ k ∈ cutAssignments d M, cutProduct N k

/-- An upper bound on the vertex multiplicities already includes all feasible cuts. -/
theorem denominatorCount_stable (N : Fin d → ℕ) {M L : ℕ}
    (hM : ∀ i, N i ≤ M) (hL : M ≤ L) : denominatorCount N M = denominatorCount N L := by
  unfold denominatorCount
  apply sum_subset
  · intro k hk
    obtain ⟨hz, hb⟩ := mem_cutAssignments.mp hk
    exact mem_cutAssignments.mpr ⟨hz, fun e => (hb e).trans hL⟩
  · intro k hk hmissing
    obtain ⟨hz, _⟩ := mem_cutAssignments.mp hk
    have hex : ∃ e, M < k e := by
      by_contra! hn
      exact hmissing (mem_cutAssignments.mpr ⟨hz, hn⟩)
    obtain ⟨e, he⟩ := hex
    have h0 : e.val ≠ 0 := fun h => by
      have he₀ : e = 0 := Fin.ext h
      rw [he₀, hz.1] at he
      omega
    have hd : e.val ≠ d := fun h => by
      have hed : e = Fin.last d := Fin.ext h
      rw [hed, hz.2] at he
      omega
    have hl := e.isLt
    let i := rightVertex e (⟨by omega, by omega⟩ : edgeInternal e)
    have hi : i.castSucc = e := rightVertex_castSucc _ _
    have hinvalid : N i < k i.castSucc + k i.succ := by
      rw [hi]
      have := hM i
      omega
    exact prod_eq_zero (mem_univ i) (cutWeight_zero_of_add_gt hinvalid)

private def allDivisible (p : ℕ) (k : Fin (d+1) → ℕ) : Prop :=
  ∀ e, p ∣ k e

private def oneUnitAt (p : ℕ) (e : Fin (d+1)) (k : Fin (d+1) → ℕ) : Prop :=
  ¬p ∣ k e ∧ ∀ f, f ≠ e → p ∣ k f

private def hasOneUnit (p : ℕ) (k : Fin (d+1) → ℕ) : Prop :=
  ∃ e, oneUnitAt p e k

private noncomputable def divisibleAssignments (d p M : ℕ) : Finset (Fin (d+1) → ℕ) := by
  classical
  exact (cutAssignments d M).filter (allDivisible p)

private noncomputable def otherAssignments (d p M : ℕ) : Finset (Fin (d+1) → ℕ) := by
  classical
  exact (cutAssignments d M).filter (fun k => ¬allDivisible p k)

private noncomputable def singleUnitAssignments (d p M : ℕ) : Finset (Fin (d+1) → ℕ) := by
  classical
  exact (cutAssignments d M).filter (hasOneUnit p)

private noncomputable def multiUnitAssignments (d p M : ℕ) : Finset (Fin (d+1) → ℕ) := by
  classical
  exact (otherAssignments d p M).filter (fun k => ¬hasOneUnit p k)

private theorem sum_divisible_rescale (N : Fin d → ℕ) (M : ℕ) :
    (∑ k ∈ divisibleAssignments d p (p*M), (cutProduct (fun i => p*N i) k : ℚ)) =
      ∑ k ∈ cutAssignments d M, (cutProduct (fun i => p*N i) (fun e => p*k e) : ℚ) := by
  classical
  have hp := Fact.out (p := p.Prime)
  apply sum_nbij' (fun k e => k e / p) (fun k e => p*k e)
  · intro k hk
    obtain ⟨hk, hd⟩ := mem_filter.mp hk
    obtain ⟨hz, hM⟩ := mem_cutAssignments.mp hk
    apply mem_cutAssignments.mpr
    refine ⟨⟨by simp [hz.1], by simp [hz.2]⟩, ?_⟩
    intro e
    have he := hM e
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_cancel' (hd e)).symm ▸ he) hp.pos
  · intro k hk
    obtain ⟨hz, hM⟩ := mem_cutAssignments.mp hk
    apply mem_filter.mpr
    refine ⟨mem_cutAssignments.mpr ⟨⟨by simp [hz.1], by simp [hz.2]⟩,
      fun e => Nat.mul_le_mul_left p (hM e)⟩, fun e => dvd_mul_right p (k e)⟩
  · intro k hk
    funext e
    exact Nat.mul_div_cancel' ((mem_filter.mp hk).2 e)
  · intro k hk
    funext e
    exact Nat.mul_div_cancel_left (k e) hp.pos
  · intro k hk
    have he : (fun e => p*(k e/p)) = k := funext fun e =>
      Nat.mul_div_cancel' ((mem_filter.mp hk).2 e)
    rw [he]

private theorem update_in_cutAssignments {M : ℕ} {k : Fin (d+1) → ℕ}
    (hk : k ∈ cutAssignments d M) {e : Fin (d+1)} (he : edgeInternal e)
    {a : ℕ} (ha : a ≤ M) : Function.update k e a ∈ cutAssignments d M := by
  obtain ⟨hz, hb⟩ := mem_cutAssignments.mp hk
  have h0 : (0 : Fin (d+1)) ≠ e := fun h => by
    have hh := congrArg Fin.val h
    change 0 = e.val at hh
    have := he.1
    omega
  have hlast : Fin.last d ≠ e := fun h => by
    have hh := congrArg Fin.val h
    change d = e.val at hh
    have := he.2
    omega
  apply mem_cutAssignments.mpr
  refine ⟨⟨by rw [Function.update_of_ne h0, hz.1], by rw [Function.update_of_ne hlast, hz.2]⟩, ?_⟩
  intro f
  by_cases h : f = e
  · subst f
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hb f

omit [Fact p.Prime] in
private theorem sum_one_fiber_reindex (N : Fin d → ℕ) (M : ℕ)
    {e : Fin (d+1)} (he : edgeInternal e) :
    (∑ k ∈ (cutAssignments d M).filter (oneUnitAt p e), (cutProduct N k : ℚ)) =
      ∑ k ∈ (divisibleAssignments d p M).filter (fun k => k e=0),
        ∑ a ∈ (range (M+1)).filter (fun a => ¬p ∣ a),
          (cutProduct N (Function.update k e a) : ℚ) := by
  classical
  let s := (divisibleAssignments d p M).filter (fun k => k e=0)
  let t := (range (M+1)).filter (fun a => ¬p ∣ a)
  let weight : (Fin (d+1) → ℕ) × ℕ → ℚ :=
    fun ka => (cutProduct N (Function.update ka.1 e ka.2) : ℚ)
  change _ = ∑ k ∈ s, ∑ a ∈ t, weight (k,a)
  rw [← sum_product s t weight]
  apply sum_nbij' (fun k => (Function.update k e 0, k e)) (fun ka => Function.update ka.1 e ka.2)
  · intro k hk
    obtain ⟨hkm, hku, hother⟩ := mem_filter.mp hk
    obtain ⟨_, hM⟩ := mem_cutAssignments.mp hkm
    apply mem_product.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨update_in_cutAssignments hkm he (Nat.zero_le M), ?_⟩,
        Function.update_self _ _ _⟩
      intro f
      change p ∣ Function.update k e 0 f
      by_cases hf : f=e
      · subst f
        rw [Function.update_self]
        exact dvd_zero _
      · rw [Function.update_of_ne hf]
        exact hother f hf
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hM e)), hku⟩
  · intro ka hka
    obtain ⟨hk, ha⟩ := mem_product.mp hka
    obtain ⟨hkm, hkd⟩ := mem_filter.mp (mem_filter.mp hk).1
    obtain ⟨hav, hau⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    refine ⟨update_in_cutAssignments hkm he (Nat.le_of_lt_succ (mem_range.mp hav)), ?_⟩
    refine ⟨by rwa [Function.update_self], ?_⟩
    intro f hf
    rw [Function.update_of_ne hf]
    exact hkd f
  · intro k hk
    funext f
    change Function.update (Function.update k e 0) e (k e) f = k f
    by_cases hf : f=e
    · subst f
      rw [Function.update_self]
    · rw [Function.update_of_ne hf, Function.update_of_ne hf]
  · intro ka hka
    obtain ⟨hk, _⟩ := mem_product.mp hka
    apply Prod.ext
    · funext f
      change Function.update (Function.update ka.1 e ka.2) e 0 f = ka.1 f
      by_cases hf : f=e
      · subst f
        rw [Function.update_self, (mem_filter.mp hk).2]
      · rw [Function.update_of_ne hf, Function.update_of_ne hf]
    · exact Function.update_self _ _ _
  · intro k hk
    have heq : Function.update (Function.update k e 0) e (k e) = k := by
      funext f
      by_cases hf : f=e
      · subst f
        rw [Function.update_self]
      · rw [Function.update_of_ne hf, Function.update_of_ne hf]
    simp only [weight, heq]

private theorem single_unit_total_bound {r M : ℕ} (hr : 0 < r) (hp5 : 5 ≤ p)
    {N : Fin d → ℕ} (hN : ∀ i, p^r ∣ N i) (hM : ∀ i, N i ≤ M) :
    valGE p (3*(r : ℤ))
      (∑ k ∈ singleUnitAssignments d p M, (cutProduct N k : ℚ)) := by
  classical
  let fiber := fun e : Fin (d+1) => (cutAssignments d M).filter (oneUnitAt p e)
  have hcover : univ.biUnion fiber = singleUnitAssignments d p M := by
    ext k
    constructor
    · intro hk
      obtain ⟨e, _, he⟩ := mem_biUnion.mp hk
      obtain ⟨hk, hu⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hk, e, hu⟩
    · intro hk
      obtain ⟨hk, e, he⟩ := mem_filter.mp hk
      exact mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨hk, he⟩⟩
  have hd : ((univ : Finset (Fin (d+1))) : Set (Fin (d+1))).PairwiseDisjoint fiber := by
    intro e he f hf hne
    change Disjoint (fiber e) (fiber f)
    rw [disjoint_left]
    intro k hk hfk
    have ke : oneUnitAt p e k := (mem_filter.mp hk).2
    have kf : oneUnitAt p f k := (mem_filter.mp hfk).2
    exact ke.1 (kf.2 e hne)
  rw [← hcover, sum_biUnion hd]
  apply valGE_sum
  intro e he₀
  by_cases he : edgeInternal e
  · change valGE p _ (∑ k ∈ (cutAssignments d M).filter (oneUnitAt p e), (cutProduct N k : ℚ))
    rw [sum_one_fiber_reindex N M he]
    apply valGE_sum
    intro k hk
    obtain ⟨hkm, hdiv⟩ := mem_filter.mp (mem_filter.mp hk).1
    exact single_unit_cut_sum_bound hr hp5 hN hM (mem_cutAssignments.mp hkm).1 he
      (fun f _ => hdiv f)
  · have heq : fiber e = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hkm, hku⟩ := mem_filter.mp hk
      have hz := (mem_cutAssignments.mp hkm).1
      have hd := cutDepth_eq_zero_of_unit (r := r) hku.1
      exact he (edge_internal_of_depth hz (hd.symm ▸ hr))
    rw [heq, sum_empty]
    exact valGE_zero _ _

private theorem multi_unit_total_bound {r M : ℕ} (hr : 0 < r)
    {N : Fin d → ℕ} (hN : ∀ i, p^r ∣ N i) :
    valGE p (3*(r : ℤ))
      (∑ k ∈ multiUnitAssignments d p M, (cutProduct N k : ℚ)) := by
  classical
  apply valGE_sum
  intro k hk
  obtain ⟨hk, hn⟩ := mem_filter.mp hk
  obtain ⟨hk, hd⟩ := mem_filter.mp hk
  have hz := (mem_cutAssignments.mp hk).1
  obtain ⟨e, he⟩ : ∃ e, ¬ p ∣ k e := by
    by_contra! hh
    exact hd hh
  obtain ⟨f, hf, hfe⟩ : ∃ f, f ≠ e ∧ ¬ p ∣ k f := by
    by_contra! hh
    exact hn ⟨e, he, hh⟩
  exact (lt_or_gt_of_ne (fun heq : f.val=e.val => hf (Fin.ext heq))).elim
    (fun h => two_units_cutProduct_bound hr hN hz h hfe he)
    (fun h => two_units_cutProduct_bound hr hN hz h he hfe)

omit [Fact p.Prime] in
private theorem split_cut_sum (N : Fin d → ℕ) (M : ℕ) :
    (∑ k ∈ cutAssignments d M, (cutProduct N k : ℚ)) =
      (∑ k ∈ divisibleAssignments d p M, (cutProduct N k : ℚ)) +
      (∑ k ∈ singleUnitAssignments d p M, (cutProduct N k : ℚ)) +
      ∑ k ∈ multiUnitAssignments d p M, (cutProduct N k : ℚ) := by
  classical
  have heq : (otherAssignments d p M).filter (hasOneUnit p) = singleUnitAssignments d p M := by
    ext k
    constructor
    · intro hk
      obtain ⟨hk, ho⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, ho⟩
    · intro hk
      obtain ⟨hk, e, he⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk, fun h => he.1 (h e)⟩, e, he⟩
  have hh := sum_filter_add_sum_filter_not (otherAssignments d p M) (hasOneUnit p)
    (fun k => (cutProduct N k : ℚ))
  rw [heq] at hh
  change _ + (∑ k ∈ multiUnitAssignments d p M, (cutProduct N k : ℚ)) =
    ∑ k ∈ otherAssignments d p M, (cutProduct N k : ℚ) at hh
  rw [add_assoc, hh]
  symm
  exact sum_filter_add_sum_filter_not (cutAssignments d M) (allDivisible p)
    (fun k => (cutProduct N k : ℚ))

private theorem valGE_cut_difference {r M : ℕ} (hr : 0 < r) (hp5 : 5 ≤ p)
    {N : Fin d → ℕ} (hN : ∀ i, p^r ∣ p*N i) (hM : ∀ i, N i ≤ M) :
    valGE p (3*(r : ℤ)) ((denominatorCount (fun i => p*N i) (p*M) : ℚ) -
      (denominatorCount N M : ℚ)) := by
  let fine := fun i => p*N i
  have hfine : ∀ i, fine i ≤ p*M := fun i => Nat.mul_le_mul_left p (hM i)
  have hmain : valGE p (3*(r : ℤ))
      ((∑ k ∈ divisibleAssignments d p (p*M), (cutProduct fine k : ℚ)) -
        ∑ k ∈ cutAssignments d M, (cutProduct N k : ℚ)) := by
    rw [sum_divisible_rescale N M, ← sum_sub_distrib]
    apply valGE_sum
    intro k hk
    exact scaled_cutProduct_difference hr hp5 hN (mem_cutAssignments.mp hk).1
  have hsingle := single_unit_total_bound hr hp5 hN hfine
  have hmulti := multi_unit_total_bound (M := p*M) hr hN
  have he : ((denominatorCount fine (p*M) : ℚ) - (denominatorCount N M : ℚ)) =
      ((∑ k ∈ divisibleAssignments d p (p*M), (cutProduct fine k : ℚ)) -
        ∑ k ∈ cutAssignments d M, (cutProduct N k : ℚ)) +
      (∑ k ∈ singleUnitAssignments d p (p*M), (cutProduct fine k : ℚ)) +
      ∑ k ∈ multiUnitAssignments d p (p*M), (cutProduct fine k : ℚ) := by
    simp only [denominatorCount, Nat.cast_sum]
    rw [split_cut_sum (p := p) fine (p*M)]
    ring
  change valGE p _ ((denominatorCount fine (p*M) : ℚ) - (denominatorCount N M : ℚ))
  rw [he]
  exact valGE_add (valGE_add hmain hsingle) hmulti

private theorem int_modEq_of_valGE {v : ℕ} {a b : ℤ}
    (h : valGE p (v : ℤ) ((a : ℚ)-(b : ℚ))) : a ≡ b [ZMOD (p : ℤ)^v] := by
  rw [Int.modEq_iff_dvd]
  rcases h with heq | hv
  · have hn : a = b := by exact_mod_cast sub_eq_zero.mp heq
    simp [hn]
  by_cases hab : a-b = 0
  · have he := sub_eq_zero.mp hab
    simp [he]
  have hcast : ((a-b : ℤ) : ℚ) = (a : ℚ)-(b : ℚ) := by exact Int.cast_sub _ _
  rw [← hcast, padicValRat.of_int, padicValInt] at hv
  have hpos : (a-b).natAbs ≠ 0 := fun h₀ => hab (Int.natAbs_eq_zero.mp h₀)
  have hn := (padicValNat_dvd_iff_le hpos).2 (by exact_mod_cast hv)
  have hD : (p : ℤ)^v ∣ a-b := Int.dvd_natAbs.mp (by exact_mod_cast hn)
  rw [← neg_sub]
  exact dvd_neg.mpr hD

/-- The entire unshifted path cut sum satisfies cubic scaling at all levels. -/
theorem denominatorCount_scaled_modEq {r M : ℕ} (hr : 0 < r) (hp5 : 5 ≤ p)
    {N : Fin d → ℕ} (hN : ∀ i, p^r ∣ p*N i) (hM : ∀ i, N i ≤ M) :
    denominatorCount (fun i => p*N i) (p*M) ≡ denominatorCount N M [MOD p^(3*r)] := by
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_pow]
  apply int_modEq_of_valGE
  simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
  exact valGE_cut_difference hr hp5 hN hM

/-- The cut sum with the sum of the multiplicities as its canonical bound. -/
noncomputable def denominatorCoefficient (N : Fin d → ℕ) : ℕ :=
  denominatorCount N (∑ i, N i)

/-- The unshifted cut sum satisfies the entire adjacent prime-power tower. -/
theorem denominatorCoefficient_tower (hp5 : 5 ≤ p) (N : Fin d → ℕ)
    {r : ℕ} (hr : 0 < r) :
    denominatorCoefficient (fun i => p^r*N i) ≡
      denominatorCoefficient (fun i => p^(r-1)*N i) [MOD p^(3*r)] := by
  let lower : Fin d → ℕ := fun i => p^(r-1)*N i
  have hpow : p*p^(r-1) = p^r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  have hup : (fun i => p^r*N i) = fun i => p*lower i := by
    funext i
    dsimp [lower]
    rw [← Nat.mul_assoc, hpow]
  have hdiv (i : Fin d) : p^r ∣ p*lower i := by
    rw [← congrFun hup i]
    exact dvd_mul_right _ _
  rw [hup, denominatorCoefficient, denominatorCoefficient, ← mul_sum]
  apply denominatorCount_scaled_modEq hr hp5 hdiv
  intro i
  exact Finset.single_le_sum (f := lower) (fun j _ => Nat.zero_le (lower j)) (mem_univ i)

end PathWordArithmetic

#print axioms PathWordArithmetic.denominatorCount_scaled_modEq
#print axioms PathWordArithmetic.denominatorCoefficient_tower
#print axioms PathWordArithmetic.denominatorCount_stable
