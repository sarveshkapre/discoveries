module

public import SignedMultiplicity
public import FiveDigitCarries
public import AffineData

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

def signedDigits (h a m e Q V U J p q v u j i k l t : ℤ) : Five ℤ :=
  ⟨p+i,q-i*Q+k,v-i*V-k*m+l,u-i*U-k*m-l*h+t,j-i*J-k*e-l-t*a⟩

def signedMass (x : Five ℤ) : ℤ := max x.top 0+mass x.fourth x.third x.second x.units

def RejectFixed (h s a m e Q V U J p q v u j i k l t : ℤ) : Prop :=
  let x := signedDigits h a m e Q V U J p q v u j i k l t
  h < signedMass x ∨ h < s+signedMass (x.map Neg.neg)

instance (h s a m e Q V U J p q v u j i k l t : ℤ) :
    Decidable (RejectFixed h s a m e Q V U J p q v u j i k l t) := by unfold RejectFixed; infer_instance

def ValidFixed (h s a m e Q V U J p q v u j : ℤ) : Prop :=
  ∀ (i : Fin 4) (k : Fin 7) (l : Fin 11) (t : Fin 15),
    RejectFixed h s a m e Q V U J p q v u j ((i.val:ℤ)-1) ((k.val:ℤ)-3) ((l.val:ℤ)-5) ((t.val:ℤ)-7)

instance (h s a m e Q V U J p q v u j : ℤ) : Decidable (ValidFixed h s a m e Q V U J p q v u j) := by
  unfold ValidFixed
  infer_instance

theorem rejects_fixed {h s a m e Q V U J p q v u j i k l t : ℤ}
    (hValid : ValidFixed h s a m e Q V U J p q v u j)
    (hi : -1 ≤ i ∧ i ≤ 2) (hk : -3 ≤ k ∧ k ≤ 3)
    (hl : -5 ≤ l ∧ l ≤ 5) (ht : -7 ≤ t ∧ t ≤ 7) :
    RejectFixed h s a m e Q V U J p q v u j i k l t := by
  let I : Fin 4 := ⟨(i+1).toNat,by omega⟩
  let K : Fin 7 := ⟨(k+3).toNat,by omega⟩
  let L : Fin 11 := ⟨(l+5).toNat,by omega⟩
  let T : Fin 15 := ⟨(t+7).toNat,by omega⟩
  have hI : (I.val:ℤ)-1=i := by dsimp [I]; omega
  have hK : (K.val:ℤ)-3=k := by dsimp [K]; omega
  have hL : (L.val:ℤ)-5=l := by dsimp [L]; omega
  have hT : (T.val:ℤ)-7=t := by dsimp [T]; omega
  simpa only [hI,hK,hL,hT] using hValid I K L T

theorem excludes_fixed {h s a c d G m e Q V U J p q v u j P N K L M : ℤ}
    (hs : 1 ≤ s) (hr : Radices h a c d G m e Q V U J)
    (hx : Digits a c d G q v u j)
    (hv : ValidFixed h s a m e Q V U J p q v u j)
    (hp : max P 0+mass N K L M ≤ h)
    (hn : s+max (-P) 0+mass (-N) (-K) (-L) (-M) ≤ h)
    (he : p*G+q*d+v*c+u*a+j=P*G+N*d+K*c+L*a+M) : False := by
  obtain ⟨i,k,l,t,hi,hk,hl,ht,ei,ek,el,et,ej⟩ :=
    signed_five_carries hr hx hp (by omega) he
  have hbad := rejects_fixed hv hi hk hl ht
  rw [ei,ek,el,et,ej] at hp hn
  simp only [RejectFixed,signedDigits,signedMass,Five.map] at hbad
  exact hbad.elim (not_lt_of_ge hp) (not_lt_of_ge (by simpa only [←add_assoc] using hn))

theorem fixed_admissible {h x : ℕ} {a c d G : ℤ}
    (hh : 1 ≤ h) (hgx : g h 5 < x)
    (ha : (g h 2 : ℤ)=a) (hc : (g h 3 : ℤ)=c) (hd : (g h 4 : ℤ)=d) (hG : (g h 5 : ℤ)=G)
    (hcap : (h:ℤ)*G < 3*(x:ℤ))
    (hexclude : ∀ s : ℤ, (s=1 ∨ s=2) → ∀ P N K L M : ℤ,
        max P 0+mass N K L M ≤ (h:ℤ) → s+max (-P) 0+mass (-N) (-K) (-L) (-M) ≤ (h:ℤ) →
        s*(x:ℤ)=P*G+N*d+K*c+L*a+M → False) : Admissible h (positivePrefix h 5) x := by
  apply (admissible_iff_no_counts hh hgx).mpr
  intro s ps ns hCount
  have hcap' := collision_capacity hh hCount
  have hs : (s:ℤ)=1 ∨ (s:ℤ)=2 := by
    have h₁ := hCount.1
    by_contra! hn
    have hs : 3 ≤ s := by omega
    have h₀ : ((3*x:ℕ):ℤ) ≤ ((h*g h 5:ℕ):ℤ) := by
      exact_mod_cast (Nat.mul_le_mul_right x hs).trans hcap'
    push_cast at h₀
    rw [hG] at h₀
    omega
  obtain ⟨P,N,K,L,M,hp,hn,he⟩ := signed_of_counts hh ha hc hd hG hCount
  exact hexclude s hs P N K L M hp hn he

end A369819

#print axioms A369819.fixed_admissible
