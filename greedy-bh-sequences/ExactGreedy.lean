module

public import ApplyCarry
public import UpperGreedy

@[expose] public section

open GreedyQuasipolynomial
open A369818

namespace A369819

/-- An admissible proposed value with complete coverage before it is the exact minimum. -/
theorem exact_of_covers {h : ℕ} {a c d G m e Q V U J U₀ J₀ P q₀ v₀ u₀ j₀ : ℤ}
    (hh : 1 ≤ h)
    (ha : (g h 2 : ℤ)=a) (hc : (g h 3 : ℤ)=c)
    (hd : (g h 4 : ℤ)=d) (hG : (g h 5 : ℤ)=G)
    (hr : Radices h a c d G m e Q V U J)
    (hx : Digits a c d G q₀ v₀ u₀ j₀)
    (he : m*a+e=U₀*a+J₀) (hJ₀ : 0 ≤ J₀ ∧ J₀ < a)
    (hp : 2 ≤ P) (hp2 : (h:ℤ) < 2*P)
    (hexclude : ∀ i k l t : ℤ,
      (-1 ≤ i ∧ i ≤ 2) → (-3 ≤ k ∧ k ≤ 3) → (-5 ≤ l ∧ l ≤ 5) → (-7 ≤ t ∧ t ≤ 7) →
      ¬ CarryBudget h a m e Q V U J P q₀ v₀ u₀ j₀ i k l t)
    (hfull : ∀ q v u j : ℤ, CanonicalBlock h m Q V U J U₀ J₀ q v u j →
      HasCarry h a m e Q V U J (P-1) q v u j)
    (htop : ∀ q v u j : ℤ, CanonicalBlock h m Q V U J U₀ J₀ q v u j →
      TailBelow q v u j q₀ v₀ u₀ j₀ → HasCarry h a m e Q V U J P q v u j) :
    (g h 6 : ℤ) = P*G+q₀*d+v₀*c+u₀*a+j₀ := by
  let z := P*G+q₀*d+v₀*c+u₀*a+j₀
  have ho := hr.ordered
  have hg : 0 < G := by omega
  have hpe : G < z := by
    have hmul := mul_le_mul_of_nonneg_right hp hg.le
    have htail := hx.tail
    dsimp [z]
    omega
  let x := z.toNat
  have hcast : (x:ℤ)=z := Int.toNat_of_nonneg (by omega)
  have h5x : g h 5 < x := by omega
  have hx2 : (h:ℤ)*G < 2*(x:ℤ) := by
    rw [hcast]
    have hm := mul_lt_mul_of_pos_right hp2 hg
    rw [mul_assoc] at hm
    have htail := hx.tail
    dsimp [z]
    omega
  have hA : Admissible h (positivePrefix h 5) x := by
    apply admissible_of_signed_exclusion hh h5x ha hc hd hG hx2
    intro S B C D E hp' hn' hval
    rw [hcast] at hval
    dsimp [z] at hval
    obtain ⟨i,k,l,t,hi,hk,hl,ht,ei,ek,el,et,ee⟩ :=
      signed_five_carries hr hx hp' hn' hval
    have hN : 0 ≤ P+i := by omega
    rw [ei,ek,el,et,ee,max_eq_left hN] at hp'
    rw [ei,ek,el,et,ee,max_eq_right (neg_nonpos.mpr hN),zero_add] at hn'
    exact hexclude i k l t hi hk hl ht ⟨hN,hp',hn'⟩
  have hu : g h 6 ≤ x := g_le_of_admissible hA
  have hl : x ≤ g h 6 := by
    by_contra! hn
    let y := g h 6
    have hy : Admissible h (positivePrefix h 5) y := g_succ_admissible hh 5
    have hmon : g h 5 < y := (g_strictMono hh) (by decide)
    have hy' : (y:ℤ) < z := by rw [←hcast]; exact_mod_cast hn
    have hsmall : G ≤ (y:ℤ) := by exact hG ▸ (Int.ofNat_le.mpr hmon.le)
    obtain ⟨p,q,v,u,j,hp',hval,hDigits,hCan⟩ := canonical_five hr hsmall he hJ₀
    have hcomp : p*G+(q*d+v*c+u*a+j) < P*G+(q₀*d+v₀*c+u₀*a+j₀) := by
      simp only [z] at hy'
      linarith only [hy',hval]
    have hp'cases := (radix_lt_iff hg hDigits.tail hx.tail).mp hcomp
    have hcarry : HasCarry h a m e Q V U J p q v u j := by
      rcases hp'cases with hf | ⟨heq,ht⟩
      · apply lower_top_carry hp' (show p ≤ P-1 by omega) (hfull q v u j hCan)
        intro i k l t hs
        exact carry_top_bound hr hDigits hs
      · rw [heq]
        exact htop q v u j hCan ((tailBelow_iff (by omega) (by omega) (by omega) hDigits hx).mp ht)
    obtain ⟨ps,ns,hcol⟩ := apply_carry hh ha hc hd hG hr hval hcarry
    exact (admissible_iff_no_counts hh hmon).mp hy 1 ps ns hcol
  have hxy := le_antisymm hu hl
  exact (congrArg (fun t : ℕ => (t:ℤ)) hxy).trans hcast

end A369819

#print axioms A369819.exact_of_covers
