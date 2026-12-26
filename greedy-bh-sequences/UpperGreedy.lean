module

public import UpperCandidate
public import GreedyCollision

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

/-- An upper bound on collision multiplicity reduces admissibility to signed one-copy cases. -/
theorem admissible_of_signed_exclusion {h x : ℕ} {a c d G : ℤ}
    (hh : 1 ≤ h) (h5x : g h 5 < x)
    (ha : (g h 2 : ℤ) = a) (hc : (g h 3 : ℤ) = c)
    (hd : (g h 4 : ℤ) = d) (hG : (g h 5 : ℤ) = G)
    (hz2 : (h:ℤ)*G < 2*(x:ℤ))
    (hexclude : ∀ P N K L M : ℤ, max P 0+mass N K L M ≤ (h:ℤ) →
      max (-P) 0+mass (-N) (-K) (-L) (-M) < (h:ℤ) →
      (x:ℤ) = P*G+N*d+K*c+L*a+M → False) :
    Admissible h (positivePrefix h 5) x := by
  apply (admissible_iff_no_counts hh h5x).mpr
  intro s pos neg hcount
  have hbound := collision_capacity hh hcount
  have h1 : s = 1 := by
    by_contra! hne
    have hs : 2 ≤ s := by have := hcount.1; omega
    have hsx := Nat.mul_le_mul_right x hs
    have htwo : ((2*x : ℕ) : ℤ) ≤ ((h*g h 5 : ℕ) : ℤ) := by exact_mod_cast hsx.trans hbound
    push_cast at htwo
    rw [hG] at htwo
    omega
  let f (i : Fin 5) : ℤ := (pos i : ℤ)-(neg i : ℤ)
  have hpSum : ∑ i, max (f i) 0 ≤ (h:ℤ) := calc
    _ ≤ ∑ i, (pos i : ℤ) := Finset.sum_le_sum (by intro i _; dsimp [f]; omega)
    _ ≤ _ := by exact_mod_cast hcount.2.1
  have hnSum : ∑ i, max (-(f i)) 0 < (h:ℤ) := calc
    _ ≤ ∑ i, (neg i : ℤ) := Finset.sum_le_sum (by intro i _; dsimp [f]; omega)
    _ < _ := by
      have hn := hcount.2.2.1
      have hs : ∑ i, neg i < h := by omega
      exact_mod_cast hs
  have he : (x:ℤ) = ∑ i : Fin 5, f i*(g h (i.val+1) : ℤ) := by
    have he := hcount.2.2.2
    rw [h1,one_mul] at he
    have he' : (x:ℤ)+(∑ i : Fin 5, neg i*g h (i.val+1) : ℕ) =
        (∑ i : Fin 5, pos i*g h (i.val+1) : ℕ) := by exact_mod_cast he
    push_cast at he'
    simp only [f,sub_mul,Finset.sum_sub_distrib]
    omega
  have hw : (x:ℤ) = f 4*G+f 3*d+f 2*c+f 1*a+f 0 := by
    norm_num [Fin.sum_univ_succ] at he
    rw [g_one hh,ha,hc,hd,hG] at he
    change (x:ℤ) = f 0*1+(f 1*a+(f 2*c+(f 3*d+f 4*G))) at he
    linarith only [he]
  have hp' : max (f 4) 0 + mass (f 3) (f 2) (f 1) (f 0) ≤ (h:ℤ) := by
    norm_num [Fin.sum_univ_succ] at hpSum
    change max (f 0) 0+(max (f 1) 0+(max (f 2) 0+(max (f 3) 0+max (f 4) 0))) ≤ _ at hpSum
    unfold mass
    omega
  have hn' : max (-(f 4)) 0 + mass (-(f 3)) (-(f 2)) (-(f 1)) (-(f 0)) < (h:ℤ) := by
    norm_num [Fin.sum_univ_succ] at hnSum
    change max (-(f 0)) 0+(max (-(f 1)) 0+(max (-(f 2)) 0+
      (max (-(f 3)) 0+max (-(f 4)) 0))) < _ at hnSum
    unfold mass
    omega
  exact hexclude _ _ _ _ _ hp' hn' hw

/-- Translating the signed-digit certificate back to the actual greedy sequence. -/
theorem upper_of_radices (odd : Bool) {h : ℕ} {a c d G m e Q V U J : ℤ}
    (hh : 20000 ≤ h)
    (ha : (g h 2 : ℤ) = a) (hc : (g h 3 : ℤ) = c)
    (hd : (g h 4 : ℤ) = d) (hG : (g h 5 : ℤ) = G)
    (hr : Radices h a c d G m e Q V U J) (hclose : PrefixClose odd h m e Q V U J)
    (ht : Digits a c d G (candidateQ h) (candidateV h) (candidateU h) (candidateJ odd h)) :
    (g h 6 : ℤ) < (candidateP h+1)*G := by
  let p := candidateP h
  let z := p*G+candidateQ h*d+candidateV h*c+candidateU h*a+candidateJ odd h
  have hp : 2 ≤ p ∧ (h:ℤ) < 2*p := by dsimp [p,candidateP]; omega
  have hpos : 0 < G := by have := hr.ordered; omega
  have hzG : G < z := by
    have h := mul_le_mul_of_nonneg_right hp.1 hpos.le
    dsimp [z]
    have ht := ht.tail
    omega
  have hz2 : (h:ℤ)*G < 2*z := by
    have hpG := mul_lt_mul_of_pos_right hp.2 hpos
    rw [mul_assoc] at hpG
    dsimp [z]
    have ht := ht.tail
    omega
  let x := z.toNat
  have hx : (x:ℤ) = z := Int.toNat_of_nonneg (by omega)
  have h5x : g h 5 < x := by omega
  have hsmall : 1 ≤ h := by omega
  have hA : Admissible h (positivePrefix h 5) x := by
    apply admissible_of_signed_exclusion hsmall h5x ha hc hd hG (by simpa only [hx] using hz2)
    intro P N K L M hp' hn' hw
    rw [hx] at hw
    dsimp only [z] at hw
    obtain ⟨d0,d1,d2,d3,h0,h1,h2,h3,e0,e1,e2,e3,e4⟩ :=
      signed_five_carries hr ht hp' hn' hw
    rw [e0,e1,e2,e3,e4] at hp' hn'
    have hnP : 0 ≤ p+d0 := by omega
    rw [max_eq_left hnP] at hp'
    rw [max_eq_right (neg_nonpos.mpr hnP),zero_add] at hn'
    exact no_candidate_carry odd (by exact_mod_cast hh) hr.a_eq hclose h0 h1 h2 h3 ⟨hp',hn'⟩
  have hres : g h 6 ≤ x := g_le_of_admissible hA
  have hres' : (g h 6 : ℤ) ≤ (x:ℤ) := by exact_mod_cast hres
  have hlast : (x:ℤ) < (candidateP h+1)*G := by
    have ht := ht.tail
    rw [hx,add_mul,one_mul]
    dsimp only [z,p]
    omega
  exact hres'.trans_lt hlast

end A369819

#print axioms A369819.upper_of_radices
