module

public import BalancedElections

@[expose] public section

/-!
# Odd attainment and the product formula without an electorate cutoff

Against a budget indexed by (u,v), use 2u−1 districts when the electorate
permits it. Win the u smallest. The formula remains an upper bound when
the district sizes are far from 2v. Conversely, election_product extracts
a pair from a winning election, including one with an even count.
-/

namespace LastEven

def oddWin (n V : ℕ) : Prop :=
  ∃ (d : ℕ) (xs : List District), 1 ≤ d ∧ (∀ x ∈ xs, admissible d x) ∧
    (xs.map District.size).sum = n ∧ (xs.map District.votes).sum = V ∧
    0 < (xs.map score).sum ∧ ¬ Even xs.length

lemma oddWin.feasible {n V : ℕ} (h : oddWin n V) : LastEven.feasible n V := by
  obtain ⟨d,xs,hd,hx,hn,hv,hs,_⟩ := h
  exact ⟨d,xs,hd,hx,hn,hv,hs⟩

def majority (d : ℕ) := d/2+1

lemma one_district {n : ℕ} (hn : 1 ≤ n) : oddWin n (majority n) := by
  refine ⟨n,[⟨n,majority n⟩],hn,?_⟩
  simp [admissible,score,majority,Nat.even_iff]
  omega

def winBill (d u w : ℕ) := (u-w)*majority d + w*majority (d+1)

/-- With k=2u−1 districts and r larger districts, exactly r+u−k
(truncated at zero) of the u smallest districts are large. -/
lemma cheapest_wins {d k u r : ℕ} (hd : 1 ≤ d) (hk : k+1 = 2*u) (hr : r ≤ k) :
    oddWin (d*k+r) (winBill d u (r+u-k)) := by
  let w := r+u-k
  let a := u-w
  let b := k-r-a
  let c := r-w
  have hw : w ≤ u := by unfold w; omega
  have hwr : w ≤ r := by unfold w; omega
  have ha : a+w = u := by unfold a; omega
  have hl : b+c+1 = u := by unfold b c a w; omega
  have hs : a+b+w+c = k := by omega
  have hh : w+c = r := by unfold c; omega
  let x : District := ⟨d,majority d⟩
  let y : District := ⟨d+1,majority (d+1)⟩
  let z : District := ⟨d,0⟩
  let t : District := ⟨d+1,0⟩
  refine ⟨d,List.replicate a x ++ List.replicate w y ++
    List.replicate b z ++ List.replicate c t,hd,?_,?_,?_,?_,?_⟩
  · intro v hv
    simp only [List.mem_append,List.mem_replicate] at hv
    rcases hv with (((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩) <;>
      simp [admissible,x,y,z,t,majority] <;> omega
  · simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
      nsmul_eq_mul,x,y,z,t]
    linarith only [congrArg (fun m => d*m) hs,hh]
  · simp [List.map_replicate,List.sum_replicate,x,y,z,t,winBill,a,w]
  · have hx : score x = 1 := by simp [score,x,majority]; omega
    have hy : score y = 1 := by simp [score,y,majority]; omega
    have hz : score z = -1 := by simp [score,z,show 0 < d by omega]
    have ht : score t = -1 := by simp [score,t]
    simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
      nsmul_eq_mul,hx,hy,hz,ht]
    omega
  · simp only [List.length_append,List.length_replicate,Nat.even_iff]
    omega

lemma bill_le_offer {d k u r v : ℕ} (hk : k+1 = 2*u) (hr : r ≤ k) :
    winBill d u (r+u-k) ≤ offer (d*k+r) u v := by
  let w := r+u-k
  let a := u-w
  have hw : w ≤ u := by unfold w; omega
  have hwr : w ≤ r := by unfold w; omega
  have ha : a+w = u := by unfold a; omega
  change a*majority d+w*majority (d+1) ≤ u*v + (d*k+r+u+2*v-4*u*v)
  rcases lt_trichotomy (d+1) (2*v) with h|h|h
  · have hx : majority d ≤ v := by unfold majority; omega
    have hy : majority (d+1) ≤ v := by unfold majority; omega
    have ht := Nat.add_le_add (Nat.mul_le_mul_left a hx) (Nat.mul_le_mul_left w hy)
    rw [← Nat.add_mul, ha] at ht
    omega
  · have hx : majority d = v := by unfold majority; omega
    have hy : majority (d+1) = v+1 := by unfold majority; omega
    have ht : d*k+2*v+k = 4*u*v := by
      nlinarith only [congrArg (fun i => i*k) h,congrArg (fun i => i*v) hk]
    rw [hx,hy,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,← Nat.add_mul,ha]
    unfold w
    omega
  · let l := d-2*v
    have hl : d = 2*v+l := by unfold l; omega
    have hx : majority d ≤ v+1+l := by unfold majority; omega
    have hy : majority (d+1) ≤ v+1+l+1 := by unfold majority; omega
    have ht := Nat.add_le_add (Nat.mul_le_mul_left a hx) (Nat.mul_le_mul_left w hy)
    rw [Nat.mul_add w _ 1,Nat.mul_one,← Nat.add_assoc,← Nat.add_mul,ha] at ht
    have he : d*k+2*v = 4*u*v+l*k := by
      nlinarith only [congrArg (fun i => i*k) hl,congrArg (fun i => i*v) hk]
    have hmul := Nat.mul_le_mul_right l (show u ≤ k by omega)
    rw [Nat.mul_comm k] at hmul
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at ht
    omega

theorem odd_below_offer {n u v : ℕ} (hn : 1 ≤ n) (hu : 0 < u) (hv : 0 < v) :
    ∃ V ≤ offer n u v, oddWin n V := by
  let k := 2*u-1
  have hk : k+1 = 2*u := by unfold k; omega
  by_cases h : n < k
  · refine ⟨majority n,?_,one_district hn⟩
    have hx := Nat.mul_le_mul_left u hv
    unfold majority offer
    nlinarith [show n/2+1 ≤ u by omega]
  have hp : 0 < k := by omega
  have hd := Nat.div_pos (le_of_not_gt h) hp
  have hr := Nat.mod_lt n hp
  have he : n/k*k + n%k = n := by rw [Nat.mul_comm,Nat.div_add_mod]
  have h₁ := cheapest_wins hd hk hr.le
  have h₂ := bill_le_offer (d := n/k) (v := v) hk hr.le
  rw [he] at h₁ h₂
  exact ⟨_,h₂,h₁⟩

lemma all_offer_upper {n u v : ℕ} (hn : 1 ≤ n) (hu : 0 < u) (hv : 0 < v) :
    a n ≤ offer n u v := by
  obtain ⟨V,hV,h⟩ := odd_below_offer hn hu hv
  exact (Nat.sInf_le (s := {w | feasible n w}) h.feasible).trans hV

theorem all_product_minimum {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {w | ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ w = offer n u v} (a n) := by
  constructor
  · obtain ⟨u,v,hu,hv,hb,hc⟩ := election_product (attained hn)
    have hu' : 0 < u.toNat := by omega
    have hv' : 0 < v.toNat := by omega
    refine ⟨u.toNat,v.toNat,hu',hv',le_antisymm (all_offer_upper hn hu' hv') ?_⟩
    have h1 : ((u.toNat * v.toNat : ℕ):ℤ) = u*v := by
      rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    have h2 : ((4*u.toNat * v.toNat : ℕ):ℤ) = 4*u*v := by
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega)]
    have : 4*u*v = 3*u*v+u*v := by ring
    unfold offer
    omega
  · rintro _ ⟨u,v,hu,hv,rfl⟩
    exact all_offer_upper hn hu hv

/-- Even when an even district count is optimal, an odd count ties it. -/
theorem odd_optimum {n : ℕ} (hn : 1 ≤ n) : oddWin n (a n) := by
  obtain ⟨u,v,hu,hv,he⟩ := (all_product_minimum hn).1
  obtain ⟨V,hV,h⟩ := odd_below_offer hn hu hv
  have hl := Nat.sInf_le (s := {w | feasible n w}) h.feasible
  have h' : a n = V := le_antisymm hl (he.symm ▸ hV)
  exact h'.symm ▸ h

theorem step_cost {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ a (n+1) ∧ a (n+1) ≤ a n+1 := by
  obtain ⟨u,v,hu,hv,he⟩ := (all_product_minimum hn).1
  obtain ⟨i,j,hi,hj,hf⟩ := (all_product_minimum (Nat.le_add_left 1 n)).1
  have h₁ := all_offer_upper hn hi hj
  have h₂ := all_offer_upper (Nat.le_add_left 1 n) hu hv
  unfold offer at *
  omega

theorem value_343 : a 343 = 95 := by
  have hl := (step_cost (n:=342) (by decide)).1
  have hu := all_offer_upper (n:=343) (u:=19) (v:=5) (by decide) (by decide) (by decide)
  rw [value_342] at hl
  exact le_antisymm hu hl

/-- Positive product error is cheaper than a shortfall of the same size. -/
def penalty (n u v : ℕ) : ℤ :=
  let δ := (2*(u:ℤ)-1)*(4*(v:ℤ)-1) - (2*(n:ℤ)+1)
  max δ (-3*δ)

lemma price (n u v : ℕ) :
    2*(4*(offer n u v : ℤ) - n - 1) = 2*((u:ℤ)+2*v-1) + penalty n u v := by
  have ht : ((4*u*v:ℕ):ℤ) = 4*(u:ℤ)*v := by push_cast; rfl
  have he : ((n+u+2*v:ℕ):ℤ) = n+(u:ℤ)+2*v := by push_cast; rfl
  simp only [offer, Nat.cast_add, Nat.cast_mul, penalty, product_identity]
  by_cases h : 4*u*v ≤ n+u+2*v
  · have hh : 4*(u:ℤ)*v ≤ (n:ℤ)+u+2*v := by omega
    rw [Nat.cast_sub h, ht, he, max_eq_right (by linarith)]
    ring
  · have hh : (n:ℤ)+u+2*v ≤ 4*(u:ℤ)*v := by omega
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, max_eq_left (by linarith)]
    ring

/-- Every minimizer is in a short interval of sums, and minimizes the
asymmetric penalty at that sum. -/
theorem search_window {n u v : ℕ} (hn : 343 ≤ n) (hu : 0 < u) (hv : 0 < v)
    (he : a n = offer n u v) :
    (2*n).sqrt + 1 ≤ u+2*v ∧ u+2*v ≤ searchTop n + 1 ∧
    ∀ i j : ℕ, 0 < i → 0 < j → i+2*j = u+2*v → penalty n u v ≤ penalty n i j := by
  have hh := price n u v
  rw [← he] at hh
  let z := (2*n).sqrt
  let x := (u:ℤ)+2*v-1
  have hl : z*z ≤ 2*n := Nat.sqrt_le _
  have ht : 2*n < (z+1)*(z+1) := Nat.lt_succ_sqrt _
  have hz : 26 ≤ z := by nlinarith
  have ha := strict_cost hn
  have hL : 4*a n-(n+1) ≤ 2*z := by nlinarith
  have h0 : 0 ≤ penalty n u v := by unfold penalty; dsimp; omega
  have h1 : 3*(2*(n:ℤ)+1-x^2) ≤ penalty n u v := by
    unfold penalty
    refine le_trans ?_ (le_max_right _ _)
    unfold x
    nlinarith [sq_nonneg ((u:ℤ)-2*v)]
  refine ⟨?_,?_,?_⟩
  · have h2 : (z:ℤ)^2 ≤ 2*(n:ℤ) := by rw [sq]; exact_mod_cast hl
    have hx : 0 ≤ x := by unfold x; omega
    have hx' : (z:ℤ) ≤ x := by
      by_contra! h
      have hi : x+1 ≤ (z:ℤ) := by omega
      have hs : x^2 ≤ ((z:ℤ)-1)^2 := pow_le_pow_left₀ hx (by omega) 2
      have hlu : 4*(a n:ℤ)-n-1 ≤ 2*(z:ℤ) := by omega
      linarith only [h1, h2, hs, hlu, hh, hx, show (26:ℤ) ≤ z by omega, show x=(u:ℤ)+2*v-1 by rfl]
    change z+1 ≤ _
    unfold x at hx'
    omega
  · have := search_bound hn
    omega
  · intro i j hi hj hij
    have hM := all_offer_upper (by omega : 1 ≤ n) hi hj
    have hP := price n i j
    omega

end LastEven
