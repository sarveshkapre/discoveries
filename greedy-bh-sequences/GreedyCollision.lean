module

public import GreedyBounds

@[expose] public section

open scoped BigOperators
open A369818

namespace GreedyQuasipolynomial

/-- A collision in which the candidate appears s more times on one side. The
remaining multiplicities use the first k positive terms, and zeros fill out the sums. -/
def CountsCollision (h k x s : ℕ) (p q : Fin k → ℕ) : Prop :=
  1 ≤ s ∧ (∑ i, p i) ≤ h ∧ s+(∑ i, q i) ≤ h ∧
    s*x+(∑ i, q i*g h (i.val+1)) = ∑ i, p i*g h (i.val+1)

private theorem preceding_le {h k : ℕ} (hh : 1 ≤ h) (i : Fin k) :
    g h (i.val+1) ≤ g h k :=
  (g_strictMono hh).monotone (by have := i.isLt; omega)

theorem collision_capacity {h k x s : ℕ} (hh : 1 ≤ h) {p q : Fin k → ℕ}
    (hc : CountsCollision h k x s p q) : s*x ≤ h*g h k := by
  have hv : (∑ i, p i*g h (i.val+1)) ≤ h*g h k := calc
    _ ≤ ∑ i, p i*g h k := Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (preceding_le hh i))
    _ = (∑ i, p i)*g h k := by rw [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hc.2.1
  have hbalance := hc.2.2.2
  omega

theorem admissible_iff_no_counts {h k x : ℕ} (hh : 1 ≤ h)
    (hx : g h k < x) :
    Admissible h (positivePrefix h k) x ↔
    ∀ (s : ℕ) (p q : Fin k → ℕ), CountsCollision h k x s p q → False := by
  classical
  let W (i : Fin k) := g h (i.val+1)
  have hT : positivePrefix h k = Finset.univ.image W := positivePrefix_fin_image h k
  have hW : Function.Injective W := by
    intro i j h
    exact Fin.ext (Nat.succ.inj ((g_strictMono hh).injective h))
  have ht : ∀ y ∈ positivePrefix h k, y < x := by
    intro y hy
    rw [hT] at hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact (preceding_le hh i).trans_lt hx
  have h0 : 0 < x := by omega
  have hxT : x ∉ positivePrefix h k := fun hxT => (lt_irrefl x) (ht x hxT)
  obtain ⟨hz,hBn⟩ := prefix_wellformed hh k
  have hb := extension_iff_no_collision hz hxT h0.ne' hBn
  constructor
  · intro hA s p q hc
    have hnoc := hb.mp hA.2.2
    let z (y : ℕ) : ℤ := ∑ i : Fin k, if W i=y then (p i:ℤ)-(q i:ℤ) else 0
    have hzw (i : Fin k) : z (W i) = (p i:ℤ)-(q i:ℤ) := by
      simp [z,hW.eq_iff]
    apply hnoc (s:ℤ) z (by exact_mod_cast hc.1)
    · rw [hT, Finset.sum_image hW.injOn]
      calc
        _ ≤ ∑ i, (p i:ℤ) := Finset.sum_le_sum (by intro i _; rw [hzw]; omega)
        _ ≤ _ := by exact_mod_cast hc.2.1
    · rw [hT, Finset.sum_image hW.injOn]
      have hsum : ∑ i, max (-(z (W i))) 0 ≤ ∑ i, (q i:ℤ) :=
        Finset.sum_le_sum (by intro i _; rw [hzw]; omega)
      have hb : (s:ℤ)+(∑ i, (q i:ℤ)) ≤ (h:ℤ) := by exact_mod_cast hc.2.2.1
      omega
    · rw [hT, Finset.sum_image hW.injOn]
      simp_rw [hzw,sub_mul,Finset.sum_sub_distrib,←Nat.cast_mul,←Nat.cast_sum]
      have hh : (s:ℤ)*(x:ℤ)+(∑ i, q i*W i : ℕ) = (∑ i, p i*W i : ℕ) := by
        exact_mod_cast hc.2.2.2
      omega
  · intro hnoc
    refine ⟨h0,ht,hb.mpr ?_⟩
    intro s z hs hp hn hv
    rw [hT, Finset.sum_image hW.injOn] at hp hn hv
    let p (i : Fin k) := (z (W i)).toNat
    let q (i : Fin k) := (-z (W i)).toNat
    have hpq (i : Fin k) : (p i:ℤ)-(q i:ℤ)=z (W i) := by
      dsimp [p,q]
      omega
    have hs' : (s.toNat:ℤ)=s := Int.toNat_of_nonneg (by omega)
    apply hnoc s.toNat p q
    refine ⟨by omega,?_,?_,?_⟩
    · exact_mod_cast (show (∑ i, (p i:ℤ)) ≤ (h:ℤ) by simpa [p,Int.toNat_eq_max] using hp)
    · exact_mod_cast (show (s.toNat:ℤ)+(∑ i, (q i:ℤ)) ≤ (h:ℤ) by
        simpa [q,hs',Int.toNat_eq_max] using hn)
    · simp_rw [← hpq,sub_mul,Finset.sum_sub_distrib,←Nat.cast_mul,←Nat.cast_sum] at hv
      have he : (s.toNat:ℤ)*(x:ℤ)+((∑ i, q i*W i : ℕ):ℤ)=((∑ i, p i*W i : ℕ):ℤ) := by
        rw [hs']
        omega
      exact_mod_cast he

/-- For candidates large enough to include the greedy value, the number of new
copies in an obstruction has a bound independent of h. -/
theorem collision_multiplicity_bound {h k x s : ℕ} (hh : 1 ≤ h) {p q : Fin k → ℕ}
    (hx : h^k ≤ (2*(k+1)^(k+1))*x) (hc : CountsCollision h k x s p q) :
    s ≤ (2*(k+1)^(k+1))*2^k := by
  let A := 2*(k+1)^(k+1)
  have hx0 : 0 < x := by
    have hp : 0 < h^k := Nat.pow_pos hh
    by_contra! h'
    have hxz : x=0 := by omega
    rw [hxz,mul_zero] at hx
    omega
  have hcap := collision_capacity hh hc
  have hg : h*g h k ≤ 2^k*h^k := by
    cases k with
    | zero => simp [g]
    | succ k =>
      have hpow : (h+1)^k ≤ 2^k*h^k := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega) _
      calc
        _ ≤ h*((h+1)^k) := Nat.mul_le_mul_left _ (g_upper hh k)
        _ ≤ h*(2^k*h^k) := Nat.mul_le_mul_left _ hpow
        _ ≤ 2^(k+1)*h^(k+1) := by
          rw [pow_succ' h]
          have hp : 2^k ≤ 2^(k+1) := by rw [pow_succ]; omega
          have hh' := Nat.mul_le_mul_right (h*h^k) hp
          simpa only [mul_left_comm h, mul_assoc] using hh'
  have hs : s*h^k ≤ (A*2^k)*h^k := calc
    _ ≤ s*(A*x) := Nat.mul_le_mul_left s hx
    _ = A*(s*x) := by ring
    _ ≤ A*(h*g h k) := Nat.mul_le_mul_left _ hcap
    _ ≤ A*(2^k*h^k) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hs (Nat.pow_pos hh)

theorem g_le_of_admissible {h k x : ℕ} (ha : Admissible h (positivePrefix h k) x) :
    g h (k+1) ≤ x := Nat.sInf_le ha

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.admissible_iff_no_counts
#print axioms GreedyQuasipolynomial.collision_multiplicity_bound
