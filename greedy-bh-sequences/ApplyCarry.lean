module

public import CanonicalFive
public import GreedyCollision

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

private theorem counts_from_signed {h k x : ℕ} (f : Fin k → ℤ)
    (hp : ∑ i, max (f i) 0 ≤ (h:ℤ)) (hn : ∑ i, max (-f i) 0 < (h:ℤ))
    (he : (x:ℤ) = ∑ i : Fin k, f i*(g h (i.val+1) : ℤ)) :
    ∃ p q, CountsCollision h k x 1 p q := by
  let p (i : Fin k) := (f i).toNat
  let q (i : Fin k) := (-f i).toNat
  have hf (i : Fin k) : (p i:ℤ)-(q i:ℤ) = f i := by dsimp [p,q]; omega
  refine ⟨p,q,by omega,?_,?_,?_⟩
  · exact_mod_cast (show ∑ i, (p i:ℤ) ≤ (h:ℤ) by simpa [p,Int.toNat_eq_max] using hp)
  · have hqn : ∑ i, q i < h := by
      exact_mod_cast (show ∑ i, (q i:ℤ) < (h:ℤ) by simpa [q,Int.toNat_eq_max] using hn)
    omega
  · simp_rw [←hf,sub_mul,Finset.sum_sub_distrib,←Nat.cast_mul,←Nat.cast_sum] at he
    have he' : (x:ℤ)+((∑ i, q i*g h (i.val+1) : ℕ):ℤ)=
        ((∑ i, p i*g h (i.val+1) : ℕ):ℤ) := by omega
    simpa using (show x+(∑ i, q i*g h (i.val+1))=∑ i, p i*g h (i.val+1) by exact_mod_cast he')

/-- Lower the top block while retaining the same signed representation of its tail. -/
theorem lower_top_carry {h a m e Q V U J p p' q v u j : ℤ}
    (h₁ : 1 ≤ p') (h₂ : p' ≤ p)
    (hd : HasCarry h a m e Q V U J p q v u j)
    (offsets : ∀ {d0 d1 d2 d3 : ℤ}, CarryBudget h a m e Q V U J p q v u j d0 d1 d2 d3 →
      -1 ≤ d0) :
    HasCarry h a m e Q V U J p' q v u j := by
  obtain ⟨d0,d1,d2,d3,hc⟩ := hd
  have hh := offsets hc
  refine ⟨d0,d1,d2,d3,?_⟩
  unfold CarryBudget at hc ⊢
  dsimp at hc ⊢
  omega

/-- A signed carry with nonnegative top digit gives a collision for the literal greedy support. -/
theorem apply_carry {h x : ℕ} {a c d G m e Q V U J p q v u j : ℤ}
    (hh : 1 ≤ h)
    (h2 : (g h 2 : ℤ)=a) (h3 : (g h 3 : ℤ)=c)
    (h4 : (g h 4 : ℤ)=d) (h5 : (g h 5 : ℤ)=G)
    (hr : Radices h a c d G m e Q V U J)
    (hx : (x:ℤ)=p*G+q*d+v*c+u*a+j)
    (hc : HasCarry h a m e Q V U J p q v u j) :
    ∃ ps ns, CountsCollision h 5 x 1 ps ns := by
  obtain ⟨d0,d1,d2,d3,hs⟩ := hc
  let P := p+d0
  let B := q-d0*Q+d1
  let C := v-d0*V-d1*m+d2
  let D := u-d0*U-d1*m-d2*(h:ℤ)+d3
  let E := j-d0*J-d1*e-d2-d3*a
  have hs' : 0 ≤ P ∧ P+mass B C D E ≤ (h:ℤ) ∧ mass (-B) (-C) (-D) (-E) < (h:ℤ) := hs
  let f (i : Fin 5) : ℤ := ![E,D,C,B,P] i
  apply counts_from_signed f
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change max E 0+(max D 0+(max C 0+(max B 0+max P 0))) ≤ _
    have hp := hs'.2.1
    rw [max_eq_left hs'.1]
    unfold mass at hp
    omega
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change max (-E) 0+(max (-D) 0+(max (-C) 0+(max (-B) 0+max (-P) 0))) < _
    have hn := hs'.2.2
    rw [max_eq_right (neg_nonpos.mpr hs'.1)]
    unfold mass at hn
    omega
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (x:ℤ)=E*(g h 1 : ℤ)+(D*(g h 2 : ℤ)+(C*(g h 3 : ℤ)+
      (B*(g h 4 : ℤ)+P*(g h 5 : ℤ))))
    rw [g_one hh,h2,h3,h4,h5,hx]
    dsimp [P,B,C,D,E]
    rw [hr.g_eq,hr.d_eq,hr.c_eq]
    ring

theorem carry_identity {h a c d G m e Q V U J : ℤ}
    (hr : Radices h a c d G m e Q V U J) (p q v u j d0 d1 d2 d3 : ℤ) :
    p*G+q*d+v*c+u*a+j =
      (p+d0)*G+(q-d0*Q+d1)*d+(v-d0*V-d1*m+d2)*c+
        (u-d0*U-d1*m-d2*h+d3)*a+(j-d0*J-d1*e-d2-d3*a) := by
  rw [hr.g_eq,hr.d_eq,hr.c_eq]
  ring

/-- The bound on the highest carry is intrinsic to a canonical signed representation. -/
theorem carry_top_bound {h a c d G m e Q V U J p q v u j d0 d1 d2 d3 : ℤ}
    (hr : Radices h a c d G m e Q V U J) (ht : Digits a c d G q v u j)
    (hs : CarryBudget h a m e Q V U J p q v u j d0 d1 d2 d3) : -1 ≤ d0 := by
  let P := p+d0
  let B := q-d0*Q+d1
  let C := v-d0*V-d1*m+d2
  let D := u-d0*U-d1*m-d2*h+d3
  let E := j-d0*J-d1*e-d2-d3*a
  have hs' : 0 ≤ P ∧ P+mass B C D E ≤ h ∧ mass (-B) (-C) (-D) (-E) < h := hs
  have hp : max P 0+mass B C D E ≤ h := by rw [max_eq_left hs'.1]; exact hs'.2.1
  have hn : max (-P) 0+mass (-B) (-C) (-D) (-E) < h := by
    rw [max_eq_right (neg_nonpos.mpr hs'.1),zero_add]
    exact hs'.2.2
  obtain ⟨e0,e1,e2,e3,h0,h1,h2,h3,hp',_⟩ :=
    signed_five_carries hr ht hp hn (carry_identity hr p q v u j d0 d1 d2 d3)
  dsimp [P] at hp'
  omega

end A369819

#print axioms A369819.apply_carry
