module

public import CanonicalBlock
public import FiveDigitCarries
public import CanonicalDigits

@[expose] public section

namespace A369819

open A369818

/-- Comparing canonical tails agrees with their mixed-radix lexicographic order. -/
theorem tailBelow_iff {a c d G q v u j Q V U J : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (h₁ : Digits a c d G q v u j) (h₂ : Digits a c d G Q V U J) :
    q*d+v*c+u*a+j < Q*d+V*c+U*a+J ↔ TailBelow q v u j Q V U J := by
  have hlast := radix_lt_iff ha h₁.units h₂.units (p := u) (q := U)
  have hmid := radix_lt_iff hc h₁.middle h₂.middle (p := v) (q := V)
  have htop := radix_lt_iff hd h₁.lower h₂.lower (p := q) (q := Q)
  simp only [add_assoc] at htop
  simp only [add_assoc,htop]
  unfold TailBelow
  have hmid' : v*c+(u*a+j) < V*c+(U*a+J) ↔
      v < V ∨ v = V ∧ (u < U ∨ u = U ∧ j < J) := by rw [hmid,hlast]
  rw [hmid']

theorem canonical_five {h a c d G m e Q V U J U₀ J₀ x : ℤ}
    (hr : Radices h a c d G m e Q V U J) (hx : G ≤ x)
    (hdigit : m*a+e = U₀*a+J₀) (hJ₀ : 0 ≤ J₀ ∧ J₀ < a) :
    ∃ p q v u j, 1 ≤ p ∧ x = p*G+q*d+v*c+u*a+j ∧
      Digits a c d G q v u j ∧ CanonicalBlock h m Q V U J U₀ J₀ q v u j := by
  have horder := hr.ordered
  have ha : 0 < a := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  have hG : 0 < G := by omega
  let p := x/G
  let r := x%G
  let q := r/d
  let s := r%d
  let v := s/c
  let t := s%c
  let u := t/a
  let j := t%a
  have hrr : 0 ≤ r ∧ r < G := ⟨Int.emod_nonneg _ hG.ne',Int.emod_lt_of_pos _ hG⟩
  have hss : 0 ≤ s ∧ s < d := ⟨Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd⟩
  have htt : 0 ≤ t ∧ t < c := ⟨Int.emod_nonneg _ hc.ne',Int.emod_lt_of_pos _ hc⟩
  have hjj : 0 ≤ j ∧ j < a := ⟨Int.emod_nonneg _ ha.ne',Int.emod_lt_of_pos _ ha⟩
  have hpx : p*G+r=x := Int.ediv_mul_add_emod _ _
  have hqr : q*d+s=r := Int.ediv_mul_add_emod _ _
  have hvs : v*c+t=s := Int.ediv_mul_add_emod _ _
  have hut : u*a+j=t := Int.ediv_mul_add_emod _ _
  have hp : 1 ≤ p := Int.le_ediv_of_mul_le hG (by simpa using hx)
  have hq : 0 ≤ q := Int.le_ediv_of_mul_le hd (by simpa using hrr.1)
  have hv : 0 ≤ v := Int.le_ediv_of_mul_le hc (by simpa using hss.1)
  have hu : 0 ≤ u := Int.le_ediv_of_mul_le ha (by simpa using htt.1)
  have hqu := (radix_lt_iff hd hss hr.g_tail (p := q) (q := Q)).mp (by
    calc
      q*d+s = r := hqr
      _ < G := hrr.2
      _ = Q*d+(V*c+U*a+J) := by rw [hr.g_eq]; ring)
  have hvu := (radix_lt_iff hc htt hr.d_tail (p := v) (q := m)).mp (by
    calc
      v*c+t = s := hvs
      _ < d := hss.2
      _ = m*c+(m*a+e) := by rw [hr.d_eq]; ring)
  have huu : u ≤ h ∧ (u=h → j=0) := by
    have hAe := hr.a_eq
    have hCe := hr.c_eq
    constructor
    · by_contra! hn
      have hmul := mul_le_mul_of_nonneg_right (show h+1 ≤ u by omega) ha.le
      rw [add_mul,one_mul] at hmul
      omega
    · intro he
      rw [he] at hut
      omega
  refine ⟨p,q,v,u,j,hp,by omega,⟨hjj,by omega,by omega,by omega⟩,?_⟩
  have hAe := hr.a_eq
  refine ⟨⟨hq,by omega⟩,⟨hv,by omega⟩,⟨hu,huu.1⟩,⟨hjj.1,by omega⟩,huu.2,?_,?_⟩
  · intro he
    have ht₀ : t < m*a+e := by omega
    rw [hdigit,←hut] at ht₀
    exact (radix_lt_iff ha hjj hJ₀).mp ht₀
  · intro he
    have hs₀ : s < V*c+U*a+J := by omega
    rw [←hvs,add_assoc] at hs₀
    rcases (radix_lt_iff hc htt hr.g_middle).mp hs₀ with hl | ⟨hl,ht₀⟩
    · exact Or.inl hl
    · rw [←hut] at ht₀
      exact Or.inr ⟨hl,(radix_lt_iff ha hjj hr.g_units).mp ht₀⟩

end A369819

#print axioms A369819.canonical_five
