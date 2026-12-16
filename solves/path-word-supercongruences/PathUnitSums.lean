import PathProducts

namespace PathWordArithmetic

open Finset DeBruijnTernary.PrimeLocal

variable {p d : ℕ} [Fact p.Prime]

private def otherVertices (l r : Fin d) : Finset (Fin d) :=
  univ.filter fun j => j ≠ l ∧ j ≠ r

omit [Fact p.Prime] in
private theorem outer_deficit_budget {r : ℕ} {k : Fin (d+1) → ℕ}
    (hz : BoundaryZero k) {e : Fin (d+1)} (he : edgeInternal e) :
    let i := leftVertex e he
    let j := rightVertex e he
    ((r : ℤ) - cutDepth p r (k i.castSucc)) + ((r : ℤ) - cutDepth p r (k j.succ)) ≤
      ∑ q ∈ otherVertices i j, vertexDeficit p r k q := by
  classical
  let i := leftVertex e he
  let j := rightVertex e he
  let l := cutDepth p r (k i.castSucc)
  let u := cutDepth p r (k j.succ)
  let w := vertexDeficit p r k
  let s := otherVertices i j
  change ((r : ℤ)-l) + ((r : ℤ)-u) ≤ ∑ q ∈ s, w q
  have horder : i.val < j.val := by
    change e.val - 1 < e.val
    have := he.1
    omega
  have hnon := vertexDeficit_nonneg (p := p) r k
  have hlmax : l ≤ r := cutDepth_le p r _
  have humax : u ≤ r := cutDepth_le p r _
  have left_witness (hl : l < r) :
      ∃ q ∈ s, q.val < i.val ∧ (r : ℤ)-l ≤ w q := by
    let q := leftVertex i.castSucc (edge_internal_of_depth hz hl)
    have hq : q.succ = i.castSucc := leftVertex_succ _ _
    have hqi : q.val < i.val := by
      have hv := congrArg Fin.val hq
      change q.val + 1 = i.val at hv
      omega
    have hnei : q ≠ i := fun h => by rw [h] at hqi; exact (lt_irrefl _) hqi
    have hnej : q ≠ j := fun h => by rw [h] at hqi; omega
    have hwl := vertexDeficit_right (p := p) r k q
    rw [hq] at hwl
    exact ⟨q, by simp [s, otherVertices, hnei, hnej], hqi, hwl⟩
  have right_witness (hu : u < r) :
      ∃ q ∈ s, i.val < q.val ∧ (r : ℤ)-u ≤ w q := by
    let q := rightVertex j.succ (edge_internal_of_depth hz hu)
    have hq : q.castSucc = j.succ := rightVertex_castSucc _ _
    have hjq : j.val < q.val := by
      have hv := congrArg Fin.val hq
      change q.val = j.val + 1 at hv
      omega
    have hiq : i.val < q.val := horder.trans hjq
    have hnei : q ≠ i := fun h => by rw [h] at hiq; exact (lt_irrefl _) hiq
    have hnej : q ≠ j := fun h => by rw [h] at hjq; exact (lt_irrefl _) hjq
    have hwr := vertexDeficit_left (p := p) r k q
    rw [hq] at hwr
    exact ⟨q, by simp [s, otherVertices, hnei, hnej], hiq, hwr⟩
  have one_term (q : Fin d) (hq : q ∈ s) : w q ≤ ∑ x ∈ s, w x := by
    have h := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hq)
      (fun z _ _ => hnon z)
    simpa using h
  by_cases hl : l < r
  · obtain ⟨q, hq, hqi, hql⟩ := left_witness hl
    by_cases hu : u < r
    · obtain ⟨z, hz', hiz, hzu⟩ := right_witness hu
      have hqz : q ≠ z := fun h => by rw [h] at hqi; omega
      have h := sum_le_sum_of_subset_of_nonneg
        (show ({q,z} : Finset (Fin d)) ⊆ s from by simp [insert_subset_iff, hq, hz'])
        (fun x _ _ => hnon x)
      rw [sum_pair hqz] at h
      linarith
    · have h := one_term q hq
      have hureq : u = r := by omega
      rw [hureq, sub_self, add_zero]
      exact hql.trans h
  · have hlreq : l = r := by omega
    rw [hlreq, sub_self, zero_add]
    by_cases hu : u < r
    · obtain ⟨q, hq, _, h⟩ := right_witness hu
      exact h.trans (one_term q hq)
    · have hureq : u = r := by omega
      rw [hureq, sub_self]
      exact sum_nonneg (fun q _ => hnon q)

private theorem choose_capped_bound {r N a : ℕ} (hN : p^r ∣ N) :
    valGE p ((r : ℤ)-cutDepth p r a) (N.choose a : ℚ) := by
  simpa only [cutWeight, Nat.choose_zero_right, mul_one] using
    (cutWeight_capped_bound (p := p) (b := 0) hN)

omit [Fact p.Prime] in
private theorem frozen_cutProduct_factor {N : Fin d → ℕ} {k : Fin (d+1) → ℕ}
    {e : Fin (d+1)} (he : edgeInternal e) (a : ℕ) :
    let i := leftVertex e he
    let j := rightVertex e he
    let l := k i.castSucc
    let u := k j.succ
    let outside := ∏ q ∈ otherVertices i j,
      (cutWeight (N q) (k q.castSucc) (k q.succ) : ℚ)
    (cutProduct N (Function.update k e a) : ℚ) =
      ((N i).choose l : ℚ)*((N j).choose u : ℚ)*outside *
        (((N i-l).choose a : ℚ)*((N j-u).choose a : ℚ)) := by
  classical
  let i := leftVertex e he
  let j := rightVertex e he
  let u := Function.update k e a
  let s := otherVertices i j
  change (cutProduct N u : ℚ) = _
  have hei : i.succ = e := leftVertex_succ _ _
  have hej : j.castSucc = e := rightVertex_castSucc _ _
  have hne : i ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    change e.val-1 = e.val at hh
    have := he.1
    omega
  have hil : i.castSucc ≠ e := fun h => by
    have hv := congrArg Fin.val h
    change e.val-1 = e.val at hv
    have := he.1
    omega
  have hjr : j.succ ≠ e := fun h => by
    have hv := congrArg Fin.val h
    change e.val+1 = e.val at hv
    omega
  have hone : ∀ q ∈ s, q.castSucc ≠ e ∧ q.succ ≠ e := by
    intro q hq
    have hn : q ≠ i ∧ q ≠ j := (mem_filter.mp hq).2
    constructor
    · intro h
      rw [← hej] at h
      exact hn.2 (Fin.castSucc_injective _ h)
    · intro h
      rw [← hei] at h
      exact hn.1 (Fin.succ_injective _ h)
  have hset : ({i,j} : Finset (Fin d)) ∪ s = univ := by
    ext q
    by_cases hi : q=i
    · simp [hi]
    by_cases hj : q=j
    · simp [hj]
    simp [s, otherVertices, hi, hj]
  have hdis : Disjoint ({i,j} : Finset (Fin d)) s := by
    rw [disjoint_left]
    intro q hq hq'
    have hn : q ≠ i ∧ q ≠ j := (mem_filter.mp hq').2
    simp [hn.1, hn.2] at hq
  have hp :
      (∏ q ∈ s, (cutWeight (N q) (u q.castSucc) (u q.succ) : ℚ)) =
       ∏ q ∈ s, (cutWeight (N q) (k q.castSucc) (k q.succ) : ℚ) := by
    apply prod_congr rfl
    intro q hq
    simp only [u, Function.update_of_ne (hone q hq).1, Function.update_of_ne (hone q hq).2]
  have hvalL : u i.castSucc = k i.castSucc := Function.update_of_ne hil _ _
  have hvalR : u j.succ = k j.succ := Function.update_of_ne hjr _ _
  have hvalE : u e = a := Function.update_self e a k
  simp only [cutProduct, Nat.cast_prod]
  rw [← hset, prod_union hdis, prod_pair hne, hp]
  rw [hei, hej, hvalL, hvalR, hvalE, cutWeight_swap (N j) a (k j.succ)]
  simp only [cutWeight, Nat.cast_mul]
  ring

/-- Summing a single unit cut with every other cut held fixed gives cubic precision. -/
theorem single_unit_cut_sum_bound {r M : ℕ} (hr : 0 < r) (hp5 : 5 ≤ p)
    {N : Fin d → ℕ} (hN : ∀ i, p^r ∣ N i) (hM : ∀ i, N i ≤ M)
    {k : Fin (d+1) → ℕ} (hz : BoundaryZero k) {e : Fin (d+1)} (he : edgeInternal e)
    (hother : ∀ f, f ≠ e → p ∣ k f) :
    valGE p (3*(r : ℤ)) (∑ a ∈ (range (M+1)).filter (fun a => ¬p ∣ a),
      (cutProduct N (Function.update k e a) : ℚ)) := by
  let i := leftVertex e he
  let j := rightVertex e he
  let l := k i.castSucc
  let u := k j.succ
  let dl := cutDepth p r l
  let du := cutDepth p r u
  let A := N i-l
  let B := N j-u
  let w := vertexDeficit p r k
  let s := otherVertices i j
  let outside := ∏ q ∈ s, (cutWeight (N q) (k q.castSucc) (k q.succ) : ℚ)
  let pref := ((N i).choose l : ℚ)*((N j).choose u : ℚ)*outside
  have hil : i.castSucc ≠ e := fun h => by
    have hv := congrArg Fin.val h
    change e.val-1 = e.val at hv
    have := he.1
    omega
  have hjr : j.succ ≠ e := fun h => by
    have hv := congrArg Fin.val h
    change e.val+1 = e.val at hv
    omega
  have hl := hother i.castSucc hil
  have hu := hother j.succ hjr
  have hdA : p^dl ∣ A := Nat.dvd_sub
    ((pow_dvd_pow p (cutDepth_le p r l)).trans (hN i)) (cutDepth_dvd r l)
  have hdB : p^du ∣ B := Nat.dvd_sub
    ((pow_dvd_pow p (cutDepth_le p r u)).trans (hN j)) (cutDepth_dvd r u)
  have hpdiv (q : Fin d) : p ∣ N q := by
    have hh := (pow_dvd_pow p (show 1 ≤ r by omega)).trans (hN q)
    simpa only [pow_one] using hh
  have hAp : p ∣ A := Nat.dvd_sub (hpdiv i) hl
  have hBp : p ∣ B := Nat.dvd_sub (hpdiv j) hu
  have hout : valGE p (((r : ℤ)-dl)+((r : ℤ)-du)) outside := by
    have hprod : valGE p (∑ q ∈ s, w q) outside := by
      apply valGE_prod s _ w
      intro q hq
      exact cutWeight_vertex_bound (hN q)
    apply valGE_mono _ hprod
    exact outer_deficit_budget (p := p) (r := r) hz he
  have hpref : valGE p (2*((r : ℤ)-dl)+2*((r : ℤ)-du)) pref := by
    have hlf := choose_capped_bound (p := p) (hN i) (a := l)
    have hrt := choose_capped_bound (p := p) (hN j) (a := u)
    have h := valGE_mul (valGE_mul hlf hrt) hout
    apply valGE_mono _ h
    change 2*((r : ℤ)-dl)+2*((r : ℤ)-du) ≤
      ((r : ℤ)-dl)+((r : ℤ)-du)+(((r : ℤ)-dl)+((r : ℤ)-du))
    linarith
  have hpairs := unit_pair_sum_capped (p := p) hp5 (M := M) (l := dl) (r := du)
    ((Nat.sub_le _ _).trans (hM i)) hAp hBp hdA hdB
  have hreindex :
      (∑ a ∈ (range (M+1)).filter (fun a => ¬p ∣ a), (cutProduct N (Function.update k e a) : ℚ)) =
        pref * ∑ a ∈ (range (M+1)).filter (fun a => ¬p ∣ a),
          (A.choose a : ℚ)*(B.choose a : ℚ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    exact frozen_cutProduct_factor he a
  rw [hreindex]
  apply valGE_mono _ (valGE_mul hpref hpairs)
  have hdl : dl ≤ r := cutDepth_le p r l
  have hdu : du ≤ r := cutDepth_le p r u
  omega

end PathWordArithmetic

#print axioms PathWordArithmetic.single_unit_cut_sum_bound
