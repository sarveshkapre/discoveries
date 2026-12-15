import PathMultinomial

namespace PathWordArithmetic

open Finset DeBruijnTernary.PrimeLocal

variable {p d : ℕ} [Fact p.Prime]

/-- Valuation of a cut, capped at the working level, with zero at full depth. -/
def cutDepth (p r k : ℕ) : ℕ :=
  if k = 0 then r else min r (padicValNat p k)

@[simp] theorem cutDepth_zero (p r : ℕ) : cutDepth p r 0 = r := by simp [cutDepth]

theorem cutDepth_le (p r k : ℕ) : cutDepth p r k ≤ r := by
  by_cases h : k = 0 <;> simp [cutDepth, h]

theorem cutDepth_dvd (r k : ℕ) : p ^ cutDepth p r k ∣ k := by
  by_cases h : k = 0
  · simp [h]
  · exact (padicValNat_dvd_iff_le h).2 (by simp [cutDepth, h])

omit [Fact p.Prime] in
theorem cutDepth_lt_data {r k : ℕ} (h : cutDepth p r k < r) :
    0 < k ∧ padicValNat p k = cutDepth p r k := by
  have hk : k ≠ 0 := by
    intro he
    simp [he] at h
  have hlt : padicValNat p k < r := by simp [cutDepth, hk] at h; exact h
  exact ⟨Nat.pos_of_ne_zero hk, by simp [cutDepth, hk, min_eq_right hlt.le]⟩

def BoundaryZero (cuts : Fin (d + 1) → ℕ) : Prop :=
  cuts 0 = 0 ∧ cuts (Fin.last d) = 0

def edgeInternal (e : Fin (d + 1)) : Prop :=
  0 < e.val ∧ e.val < d

def leftVertex (e : Fin (d + 1)) (h : edgeInternal e) : Fin d :=
  ⟨e.val - 1, by have := h.2; omega⟩

def rightVertex (e : Fin (d + 1)) (h : edgeInternal e) : Fin d :=
  ⟨e.val, h.2⟩

@[simp] theorem leftVertex_val (e : Fin (d + 1)) (h : edgeInternal e) :
    (leftVertex e h).val = e.val - 1 := rfl
@[simp] theorem rightVertex_val (e : Fin (d + 1)) (h : edgeInternal e) :
    (rightVertex e h).val = e.val := rfl

@[simp] theorem leftVertex_succ (e : Fin (d + 1)) (h : edgeInternal e) :
    (leftVertex e h).succ = e := by
  apply Fin.ext
  change e.val - 1 + 1 = e.val
  have := h.1
  omega

@[simp] theorem rightVertex_castSucc (e : Fin (d + 1)) (h : edgeInternal e) :
    (rightVertex e h).castSucc = e := Fin.ext rfl

omit [Fact p.Prime] in
theorem edge_internal_of_depth {r : ℕ} {k : Fin (d + 1) → ℕ} (hz : BoundaryZero k)
    {e : Fin (d + 1)} (he : cutDepth p r (k e) < r) : edgeInternal e := by
  have hpos := (cutDepth_lt_data he).1
  have hleft : e.val ≠ 0 := fun h => by
    have he₀ : e = 0 := Fin.ext h
    rw [he₀, hz.1] at hpos
    exact (lt_irrefl 0) hpos
  have hright : e.val ≠ d := fun h => by
    have hed : e = Fin.last d := Fin.ext h
    rw [hed, hz.2] at hpos
    exact (lt_irrefl 0) hpos
  have hsize := e.isLt
  exact ⟨by omega, by omega⟩

/-- The product attached to all vertices of a single assignment of cut counts. -/
def cutProduct (sizes : Fin d → ℕ) (k : Fin (d + 1) → ℕ) : ℕ :=
  ∏ i : Fin d, cutWeight (sizes i) (k i.castSucc) (k i.succ)

def vertexDeficit (p r : ℕ) (k : Fin (d + 1) → ℕ) (i : Fin d) : ℤ :=
  (r : ℤ) - (min (cutDepth p r (k i.castSucc)) (cutDepth p r (k i.succ)) : ℕ)

omit [Fact p.Prime] in
theorem vertexDeficit_nonneg (r : ℕ) (k : Fin (d+1) → ℕ) (i : Fin d) :
    0 ≤ vertexDeficit p r k i := by
  unfold vertexDeficit
  have := cutDepth_le p r (k i.castSucc)
  omega

omit [Fact p.Prime] in
theorem vertexDeficit_left (r : ℕ) (k : Fin (d+1) → ℕ) (i : Fin d) :
    (r : ℤ) - cutDepth p r (k i.castSucc) ≤ vertexDeficit p r k i := by
  unfold vertexDeficit
  have := min_le_left (cutDepth p r (k i.castSucc)) (cutDepth p r (k i.succ))
  omega

omit [Fact p.Prime] in
theorem vertexDeficit_right (r : ℕ) (k : Fin (d+1) → ℕ) (i : Fin d) :
    (r : ℤ) - cutDepth p r (k i.succ) ≤ vertexDeficit p r k i := by
  unfold vertexDeficit
  have := min_le_right (cutDepth p r (k i.castSucc)) (cutDepth p r (k i.succ))
  omega

omit [Fact p.Prime] in
private theorem valuation_nonneg (n : ℕ) : valGE p 0 (n : ℚ) := by
  right
  rw [padicValRat.of_nat]
  positivity

theorem cutWeight_zero_of_add_gt {N a b : ℕ} (h : N < a+b) :
    cutWeight N a b = 0 := by
  by_cases ha : N < a
  · simp [cutWeight, Nat.choose_eq_zero_of_lt ha]
  · have hb : N - a < b := by omega
    simp [cutWeight, Nat.choose_eq_zero_of_lt hb]

/-- An incoming or outgoing cut controls the valuation also in the presence of zeros. -/
theorem cutWeight_capped_bound {r N a b : ℕ} (hN : p^r ∣ N) :
    valGE p ((r : ℤ) - cutDepth p r a) (cutWeight N a b : ℚ) := by
  by_cases ha : cutDepth p r a < r
  · obtain ⟨apos, he⟩ := cutDepth_lt_data ha
    by_cases hNz : N = 0
    · rw [cutWeight_zero_of_add_gt (by omega), Nat.cast_zero]
      exact valGE_zero _ _
    have hv := (padicValNat_dvd_iff_le hNz).1 hN
    apply valGE_mono _ (cutWeight_incident_bound (p := p) (Nat.pos_of_ne_zero hNz) apos)
    have hh : (padicValNat p N : ℤ) - padicValNat p a ≤ max 0
        ((padicValNat p N : ℤ) - padicValNat p a) := le_max_right _ _
    omega
  · have he : cutDepth p r a = r := le_antisymm (cutDepth_le p r a) (by omega)
    rw [he, sub_self]
    exact valuation_nonneg _

theorem cutWeight_vertex_bound {r N a b : ℕ} (hN : p^r ∣ N) :
    valGE p ((r : ℤ) - (min (cutDepth p r a) (cutDepth p r b) : ℕ))
      (cutWeight N a b : ℚ) := by
  rcases le_total (cutDepth p r a) (cutDepth p r b) with hab | hba
  · rw [min_eq_left hab]
    exact cutWeight_capped_bound hN
  · rw [min_eq_right hba, cutWeight_swap]
    exact cutWeight_capped_bound hN

private theorem depth_mul_prime {r a : ℕ} (hr : 0 < r) :
    cutDepth p r (p * a) = cutDepth p (r - 1) a + 1 := by
  have hp := Fact.out (p := p.Prime)
  by_cases ha : a = 0
  · simp [ha, Nat.sub_add_cancel hr]
  · have hm : p * a ≠ 0 := mul_ne_zero hp.ne_zero ha
    simp only [cutDepth, ha, hm, if_false, padicValNat.mul hp.ne_zero ha, padicValNat_self]
    omega

private theorem vertex_capped_scaled_coarse {r N a b : ℕ} (hr : 0 < r)
    (hN : p^r ∣ p*N) :
    valGE p ((r : ℤ) - (min (cutDepth p r (p*a)) (cutDepth p r (p*b)) : ℕ))
      (cutWeight N a b : ℚ) := by
  have hp := Fact.out (p := p.Prime)
  have hN' : p^(r-1) ∣ N := by
    obtain ⟨m, hm⟩ := hN
    rw [← Nat.sub_add_cancel hr, pow_succ, mul_comm _ p, mul_assoc] at hm
    exact ⟨m, Nat.eq_of_mul_eq_mul_left hp.pos hm⟩
  have h := cutWeight_vertex_bound (p := p) (a := a) (b := b) hN'
  apply valGE_mono _ h
  rw [depth_mul_prime hr, depth_mul_prime hr]
  have hmin : min (cutDepth p (r-1) a + 1) (cutDepth p (r-1) b + 1) =
      min (cutDepth p (r-1) a) (cutDepth p (r-1) b) + 1 := by omega
  rw [hmin]
  omega

private theorem sum_ge_two {w : Fin d → ℤ} (hw : ∀ i, 0 ≤ w i)
    {i j : Fin d} (hne : i ≠ j) : w i + w j ≤ ∑ k : Fin d, w k := by
  have h := sum_le_sum_of_subset_of_nonneg
    (show ({i, j} : Finset (Fin d)) ⊆ univ from subset_univ _) (fun k _ _ => hw k)
  simpa [sum_pair hne] using h

private theorem sum_ge_three {w : Fin d → ℤ} (hw : ∀ i, 0 ≤ w i)
    {i j l : Fin d} (hne₁ : i ≠ j) (hne₂ : i ≠ l) (hne₃ : j ≠ l) :
    w i + w j + w l ≤ ∑ k : Fin d, w k := by
  have h := sum_le_sum_of_subset_of_nonneg
    (show ({i, j, l} : Finset (Fin d)) ⊆ univ from subset_univ _) (fun k _ _ => hw k)
  rw [sum_insert (by simp [hne₁, hne₂]), sum_pair hne₃, ← add_assoc] at h
  exact h

omit [Fact p.Prime] in
/-- At each vertex the two neighboring deficits and its ratio precision reach the target. -/
theorem vertex_precision_budget {r : ℕ} {k : Fin (d + 1) → ℕ} (hz : BoundaryZero k) (i : Fin d) :
    3*(r : ℤ) ≤ (∑ j : Fin d, vertexDeficit p r k j) +
      (max (cutDepth p r (k i.castSucc)) (cutDepth p r (k i.succ)) : ℕ) +
      2*(min (cutDepth p r (k i.castSucc)) (cutDepth p r (k i.succ)) : ℕ) := by
  let l := cutDepth p r (k i.castSucc)
  let u := cutDepth p r (k i.succ)
  let w := vertexDeficit p r k
  change 3*(r : ℤ) ≤ (∑ j : Fin d, w j) + (max l u : ℕ) + 2*(min l u : ℕ)
  have hw := vertexDeficit_nonneg (p := p) r k
  have hwl : l ≤ r := cutDepth_le p r (k i.castSucc)
  have hwu : u ≤ r := cutDepth_le p r (k i.succ)
  have hm : w i = (r : ℤ) - (min l u : ℕ) := rfl
  have imply (hs : (r : ℤ)-l + w i + ((r : ℤ)-u) ≤ ∑ j : Fin d, w j) :
      3*(r : ℤ) ≤ (∑ j : Fin d, w j) + (max l u : ℕ) + 2*(min l u : ℕ) := by
    rw [hm] at hs
    omega
  apply imply
  by_cases hl : l < r
  · let j := leftVertex i.castSucc (edge_internal_of_depth hz hl)
    have hj : j.succ = i.castSucc := leftVertex_succ _ _
    have hjlt : j.val < i.val := by
      have he := congrArg Fin.val hj
      change j.val + 1 = i.val at he
      omega
    have hneji : j ≠ i := fun he => by rw [he] at hjlt; exact (lt_irrefl _) hjlt
    have hlj : (r : ℤ)-l ≤ w j := by
      have hh := vertexDeficit_right (p := p) r k j
      rw [hj] at hh
      exact hh
    by_cases hu : u < r
    · let j' := rightVertex i.succ (edge_internal_of_depth hz hu)
      have hj' : j'.castSucc = i.succ := rightVertex_castSucc _ _
      have hj'lt : i.val < j'.val := by
        have he := congrArg Fin.val hj'
        change j'.val = i.val + 1 at he
        omega
      have hnei : i ≠ j' := fun he => by rw [he] at hj'lt; exact (lt_irrefl _) hj'lt
      have hnej : j ≠ j' := fun he => by rw [he] at hjlt; omega
      have huj : (r : ℤ)-u ≤ w j' := by
        have hh := vertexDeficit_left (p := p) r k j'
        rw [hj'] at hh
        exact hh
      have hs := sum_ge_three hw hneji hnej hnei
      linarith
    · have he : u = r := by omega
      have hs := sum_ge_two hw hneji
      rw [he, sub_self, add_zero]
      linarith
  · have he : l = r := by omega
    rw [he, sub_self, zero_add]
    by_cases hu : u < r
    · let j := rightVertex i.succ (edge_internal_of_depth hz hu)
      have hj : j.castSucc = i.succ := rightVertex_castSucc _ _
      have hne : i ≠ j := fun hij => by
        rw [← hij] at hj
        have he := congrArg Fin.val hj
        change i.val = i.val + 1 at he
        omega
      have huj : (r : ℤ)-u ≤ w j := by
        have hh := vertexDeficit_left (p := p) r k j
        rw [hj] at hh
        exact hh
      have hs := sum_ge_two hw hne
      linarith
    · have he : u = r := by omega
      rw [he, sub_self, add_zero]
      have hs := sum_le_sum_of_subset_of_nonneg
        (show ({i} : Finset (Fin d)) ⊆ univ from subset_univ _) (fun k _ _ => hw k)
      simpa using hs

private theorem factor_product_bound {ι : Type*} (s : Finset ι) (g : ι → ℚ)
    {t : ℤ} (ht : 0 ≤ t) (hg : ∀ i ∈ s, valGE p t (g i-1)) :
    valGE p t ((∏ i ∈ s, g i)-1) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using (valGE_zero p t)
  | cons i s hi ih =>
    rw [prod_cons]
    have hi' := hg i (mem_cons_self _ _)
    have hs := ih (fun j hj => hg j (mem_cons_of_mem hj))
    rw [show g i * (∏ j ∈ s, g j) - 1 =
      (g i-1)+((∏ j ∈ s, g j)-1)+(g i-1)*((∏ j ∈ s, g j)-1) by ring]
    exact valGE_add (valGE_add hi' hs) (valGE_mono (by omega) (valGE_mul hi' hs))

/-- Every all-divisible cut assignment matches its coarse assignment at full cubic precision. -/
theorem scaled_cutProduct_difference {r : ℕ} (hr : 0 < r) (hp5 : 5 ≤ p)
    {N : Fin d → ℕ} (hN : ∀ i, p^r ∣ p*N i)
    {k : Fin (d + 1) → ℕ} (hz : BoundaryZero k) :
    valGE p (3*(r : ℤ))
      ((cutProduct (fun i => p*N i) (fun e => p*k e) : ℚ) - (cutProduct N k : ℚ)) := by
  classical
  by_cases hfit : ∀ i, k i.castSucc + k i.succ ≤ N i
  · let K : Fin (d + 1) → ℕ := fun e => p*k e
    let w : Fin d → ℤ := vertexDeficit p r K
    let total : ℤ := ∑ i, w i
    let room : ℤ := max 0 (3*(r : ℤ)-total)
    have hzK : BoundaryZero K := ⟨by simp [K, hz.1], by simp [K, hz.2]⟩
    have hx (i : Fin d) : valGE p (w i) (cutWeight (N i) (k i.castSucc) (k i.succ) : ℚ) :=
      vertex_capped_scaled_coarse hr (hN i)
    have hfactors (i : Fin d) : ∃ g : ℚ,
        (cutWeight (p*N i) (p*k i.castSucc) (p*k i.succ) : ℚ) =
          (cutWeight (N i) (k i.castSucc) (k i.succ) : ℚ)*g ∧
        valGE p room (g-1) := by
      let a := cutDepth p r (K i.castSucc)
      let b := cutDepth p r (K i.succ)
      have hs := vertex_precision_budget (p := p) (r := r) hzK i
      change 3*(r : ℤ) ≤ total + (max a b : ℕ) + 2*(min a b : ℕ) at hs
      have room_le : room ≤ (max a b : ℕ) + 2*(min a b : ℕ) := by
        dsimp [room]
        omega
      rcases le_total a b with hab | hba
      · obtain ⟨g, he, hv⟩ := scaled_cutWeight_factor (p := p) hp5 (hfit i) hab
          ((pow_dvd_pow p (cutDepth_le p r _)).trans (hN i))
          (cutDepth_dvd r (K i.castSucc)) (cutDepth_dvd r (K i.succ))
        exact ⟨g, he, valGE_mono (by simpa [max_eq_right hab, min_eq_left hab] using room_le) hv⟩
      · obtain ⟨g, he, hv⟩ := scaled_cutWeight_factor (p := p) hp5 (by simpa [add_comm] using hfit i) hba
          ((pow_dvd_pow p (cutDepth_le p r _)).trans (hN i))
          (cutDepth_dvd r (K i.succ)) (cutDepth_dvd r (K i.castSucc))
        rw [cutWeight_swap (p*N i) (p*k i.succ) (p*k i.castSucc),
          cutWeight_swap (N i) (k i.succ) (k i.castSucc)] at he
        exact ⟨g, he, valGE_mono (by simpa [max_eq_left hba, min_eq_right hba] using room_le) hv⟩
    choose g hg hv using hfactors
    simp only [cutProduct, Nat.cast_prod, hg, prod_mul_distrib, ← mul_sub_one]
    have hprod := valGE_prod (p := p) univ
      (fun i : Fin d => (cutWeight (N i) (k i.castSucc) (k i.succ) : ℚ)) w (fun i _ => hx i)
    have hgprod := factor_product_bound (p := p) univ g (le_max_left _ _) (fun i _ => hv i)
    apply valGE_mono _ (valGE_mul hprod hgprod)
    change 3*(r : ℤ) ≤ total+room
    dsimp [room]
    omega
  · push Not at hfit
    obtain ⟨i, hi⟩ := hfit
    have hf : p*N i < p*k i.castSucc + p*k i.succ := by
      rw [← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left hi (Fact.out (p := p.Prime)).pos
    have hzero : cutProduct N k = 0 := prod_eq_zero (mem_univ i) (cutWeight_zero_of_add_gt hi)
    have hzero' : cutProduct (fun i => p * N i) (fun e => p*k e) = 0 :=
      prod_eq_zero (mem_univ i) (cutWeight_zero_of_add_gt hf)
    rw [hzero, hzero', sub_self]
    exact valGE_zero _ _

omit [Fact p.Prime] in
theorem cutDepth_eq_zero_of_unit {r k : ℕ} (h : ¬p ∣ k) : cutDepth p r k = 0 := by
  have hk : k ≠ 0 := fun hk => h (hk ▸ dvd_zero p)
  simp [cutDepth, hk, padicValNat.eq_zero_of_not_dvd h]

/-- Two distinct unit cuts force three distinct vertex gains. -/
theorem two_units_cutProduct_bound {r : ℕ} (hr : 0 < r) {N : Fin d → ℕ}
    (hN : ∀ i, p^r ∣ N i) {k : Fin (d+1) → ℕ} (hz : BoundaryZero k)
    {e f : Fin (d+1)} (hef : e.val < f.val) (he : ¬p ∣ k e) (hf : ¬p ∣ k f) :
    valGE p (3*(r : ℤ)) (cutProduct N k : ℚ) := by
  have hE : cutDepth p r (k e) = 0 := cutDepth_eq_zero_of_unit he
  have hF : cutDepth p r (k f) = 0 := cutDepth_eq_zero_of_unit hf
  let eL := leftVertex e (edge_internal_of_depth hz (hE.symm ▸ hr))
  let eR := rightVertex e (edge_internal_of_depth hz (hE.symm ▸ hr))
  let fR := rightVertex f (edge_internal_of_depth hz (hF.symm ▸ hr))
  let w := vertexDeficit p r k
  have heL : eL.succ = e := leftVertex_succ _ _
  have heR : eR.castSucc = e := rightVertex_castSucc _ _
  have hfR : fR.castSucc = f := rightVertex_castSucc _ _
  have hepos : 0 < e.val := (edge_internal_of_depth hz (hE.symm ▸ hr)).1
  have hne₁ : eL ≠ eR := fun h => by
    have hh := congrArg Fin.val h
    change e.val-1 = e.val at hh
    omega
  have hne₂ : eL ≠ fR := fun h => by
    have hh := congrArg Fin.val h
    change e.val-1 = f.val at hh
    omega
  have hne₃ : eR ≠ fR := fun h => by
    have hh := congrArg Fin.val h
    change e.val = f.val at hh
    omega
  have hl : (r : ℤ) ≤ w eL := by
    have hh := vertexDeficit_right (p := p) r k eL
    simpa only [heL, hE, Nat.cast_zero, sub_zero] using hh
  have hright : (r : ℤ) ≤ w eR := by
    have hh := vertexDeficit_left (p := p) r k eR
    simpa only [heR, hE, Nat.cast_zero, sub_zero] using hh
  have hf' : (r : ℤ) ≤ w fR := by
    have hh := vertexDeficit_left (p := p) r k fR
    simpa only [hfR, hF, Nat.cast_zero, sub_zero] using hh
  have hsum := sum_ge_three (vertexDeficit_nonneg (p := p) r k) hne₁ hne₂ hne₃
  have hprod : valGE p (∑ i, w i) (cutProduct N k : ℚ) := by
    simp only [cutProduct, Nat.cast_prod]
    exact valGE_prod univ _ w (fun i _ => cutWeight_vertex_bound (hN i))
  apply valGE_mono _ hprod
  change w eL + w eR + w fR ≤ ∑ i, w i at hsum
  linarith

end PathWordArithmetic

#print axioms PathWordArithmetic.scaled_cutProduct_difference
#print axioms PathWordArithmetic.two_units_cutProduct_bound
