module

public import ExactGreedy
public import FixedUpper
public import UpperBound

@[expose] public section

open GreedyQuasipolynomial
open A369818

namespace A369819

theorem literal_weights {h a c d G : ℕ} (hw : A369818.greedy h 6 = [0,1,a,c,d,G]) :
    (g h 2 : ℤ)=a ∧ (g h 3 : ℤ)=c ∧ (g h 4 : ℤ)=d ∧ (g h 5 : ℤ)=G := by
  constructor
  · rw [←greedy_getLastD_eq,←greedy_take h (show 3 ≤ 6 by decide),hw]
    rfl
  constructor
  · rw [←greedy_getLastD_eq,←greedy_take h (show 4 ≤ 6 by decide),hw]
    rfl
  constructor
  · rw [←greedy_getLastD_eq,←greedy_take h (show 5 ≤ 6 by decide),hw]
    rfl
  · rw [←greedy_getLastD_eq,hw]
    rfl

/-- Fixed-parameter minimum, allowing a separately certified multiple-copy collision. -/
theorem minimum_from_small_covers {h x : ℕ} {a c d G m e Q V U J U₀ J₀ P q₀ v₀ u₀ j₀ : ℤ}
    (hh : 1 ≤ h)
    (ha : (g h 2 : ℤ)=a) (hc : (g h 3 : ℤ)=c) (hd : (g h 4 : ℤ)=d) (hG : (g h 5 : ℤ)=G)
    (hr : Radices h a c d G m e Q V U J)
    (hxDigits : Digits a c d G q₀ v₀ u₀ j₀)
    (he : m*a+e=U₀*a+J₀) (hJ₀ : 0 ≤ J₀ ∧ J₀ < a)
    (hx : (x:ℤ)=P*G+q₀*d+v₀*c+u₀*a+j₀)
    (hA : Admissible h (positivePrefix h 5) x)
    (exceptional : ℤ → ℤ → ℤ → ℤ → Prop)
    (hFull : ∀ q v u j : ℤ, CanonicalBlock h m Q V U J U₀ J₀ q v u j →
      HasCarry h a m e Q V U J (P-1) q v u j)
    (hTop : ∀ q v u j : ℤ, CanonicalBlock h m Q V U J U₀ J₀ q v u j →
      TailBelow q v u j q₀ v₀ u₀ j₀ → HasCarry h a m e Q V U J P q v u j ∨ exceptional q v u j)
    (hExcept : ∀ (y : ℕ) (q v u j : ℤ), exceptional q v u j →
      (y:ℤ)=P*G+q*d+v*c+u*a+j → ∃ s ps ns, CountsCollision h 5 y s ps ns) :
    g h 6 = x := by
  apply le_antisymm (g_le_of_admissible hA)
  by_contra! hlt
  let y := g h 6
  have hy : Admissible h (positivePrefix h 5) y := g_succ_admissible hh 5
  have hmon : g h 5 < y := (g_strictMono hh) (by decide)
  have hy' : (y:ℤ)<(x:ℤ) := by exact_mod_cast hlt
  have hsmall : G ≤ (y:ℤ) := hG ▸ (Int.ofNat_le.mpr hmon.le)
  obtain ⟨p,q,v,u,j,hp,hval,hDigits,hCan⟩ := canonical_five hr hsmall he hJ₀
  have ho := hr.ordered
  have hcomp : p*G+(q*d+v*c+u*a+j) < P*G+(q₀*d+v₀*c+u₀*a+j₀) := by
    linarith only [hy',hx,hval]
  have hpCases := (radix_lt_iff (by omega) hDigits.tail hxDigits.tail).mp hcomp
  have hn := (admissible_iff_no_counts hh hmon).mp hy
  rcases hpCases with hlt | ⟨heq,ht⟩
  · have hCarry := lower_top_carry hp (show p ≤ P-1 by omega) (hFull q v u j hCan)
      (fun hs => carry_top_bound hr hDigits hs)
    obtain ⟨ps,ns,hcol⟩ := apply_carry hh ha hc hd hG hr hval hCarry
    exact hn 1 ps ns hcol
  · rcases hTop q v u j hCan ((tailBelow_iff (by omega) (by omega) (by omega) hDigits hxDigits).mp ht) with hb | hb
    · rw [heq] at hval
      obtain ⟨ps,ns,hcol⟩ := apply_carry hh ha hc hd hG hr hval hb
      exact hn 1 ps ns hcol
    · rw [heq] at hval
      obtain ⟨s,ps,ns,hcol⟩ := hExcept y q v u j hb hval
      exact hn s ps ns hcol

end A369819

#print axioms A369819.minimum_from_small_covers
