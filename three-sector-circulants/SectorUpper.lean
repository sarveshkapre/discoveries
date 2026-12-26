module

public import RectangleUpper

@[expose] public section

namespace ThreeQuarter

open MixedChordalRing

def SectorBall (k : ℤ) (v : Point) : Prop :=
  |v.1| + |v.2| ≤ k ∧ (0 ≤ v.1 ∨ 0 ≤ v.2)

def GroupCover {G : Type*} [AddCommGroup G] (f : Point →+ G) (k : ℤ) : Prop :=
  ∀ z : G, ∃ v, SectorBall k v ∧ f v = z

def sectorDet (p q : ℤ) (v : Point) : ℤ := p*v.2-q*v.1

section Primitive

variable {G : Type*} [AddCommGroup G]

private theorem primitive_in_line (f : Point →+ G) (a b : ℤ) (ha : 0 < a)
    (hker : f (a,b) = 0) :
    ∃ p q : ℤ, 0 < p ∧ f (p,q) = 0 ∧
      (∃ j : ℤ, 1 ≤ j ∧ a = j*p ∧ b = j*q) ∧
      ∀ v : Point, f v = 0 → sectorDet p q v = 0 → ∃ j : ℤ, v = j • (p,q) := by
  classical
  let along (n : ℕ) : Prop :=
    ∃ y : ℤ, (0 : ℤ) < n ∧ a*y = b*(n:ℤ) ∧ f ((n:ℤ),y) = 0
  have hstart : along a.toNat := by
    refine ⟨b, ?_⟩
    have he : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
    simp only [he, hker, and_true]
    exact ⟨ha, mul_comm _ _⟩
  have seed : ∃ n, along n := ⟨a.toNat, hstart⟩
  let p : ℤ := (Nat.find seed : ℕ)
  obtain ⟨q,hp,hline,hq⟩ := Nat.find_spec seed
  have hp : 0 < p := hp
  have hline : a*q = b*p := hline
  have hq : f (p,q) = 0 := hq
  have hprim (v : Point) (hv : f v = 0) (hd : sectorDet p q v = 0) :
      ∃ j : ℤ, v = j • (p,q) := by
    let j := v.1 / p
    let w : Point := v - j • (p,q)
    have hmod : w.1 = v.1 % p := by
      change v.1-j*p = _
      have hm := Int.emod_add_ediv_mul v.1 p
      dsimp [j]
      linarith only [hm]
    have hsmall : 0 ≤ w.1 ∧ w.1 < p := by
      rw [hmod]
      exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
    have hw : f w = 0 := by
      change f (v-j • (p,q)) = 0
      rw [map_sub,map_zsmul,hv,hq,zsmul_zero,sub_zero]
    have hline' : p*w.2-q*w.1 = 0 := by
      change p*(v.2-j*q)-q*(v.1-j*p) = 0
      unfold sectorDet at hd
      linear_combination hd
    have hsource : a*w.2 = b*w.1 := by
      have hm : p*(a*w.2-b*w.1) = 0 := by
        linear_combination a*hline' + w.1*hline
      have hh := (mul_eq_zero.mp hm).resolve_left hp.ne'
      linarith only [hh]
    have hzero : w.1 = 0 := by
      by_contra hn
      have hcast : (w.1.toNat : ℤ) = w.1 := Int.toNat_of_nonneg hsmall.1
      have halong : along w.1.toNat := by
        refine ⟨w.2, ?_⟩
        rw [hcast]
        exact ⟨by omega, hsource, by simpa only [Prod.eta] using hw⟩
      have hmin := Nat.find_min' seed halong
      have hstrict : w.1.toNat < Nat.find seed := by
        have hc : (w.1.toNat : ℤ) < (Nat.find seed : ℤ) := by rw [hcast]; exact hsmall.2
        exact_mod_cast hc
      exact (not_lt_of_ge hmin) hstrict
    have hzero' : w.2 = 0 := by
      rw [hzero, mul_zero, sub_zero] at hline'
      exact (mul_eq_zero.mp hline').resolve_left hp.ne'
    have he : w = 0 := Prod.ext hzero hzero'
    exact ⟨j, sub_eq_zero.mp he⟩
  obtain ⟨j,hj⟩ := hprim (a,b) hker (by
    unfold sectorDet
    dsimp
    linear_combination -hline)
  have hja := congrArg Prod.fst hj
  have hjb := congrArg Prod.snd hj
  change a = j*p at hja
  change b = j*q at hjb
  have hjpos : 1 ≤ j := by
    by_contra! h
    nlinarith only [hja,ha,mul_nonpos_of_nonpos_of_nonneg (show j ≤ 0 by omega) hp.le]
  exact ⟨p,q,hp,hq,⟨j,hjpos,hja,hjb⟩,hprim⟩

end Primitive

section Index

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem det_rep_bound {p q r k : ℤ} {v : Point}
    (hp : |p| ≤ r) (hq : |q| ≤ r) (hv : SectorBall k v) :
    |sectorDet p q v| ≤ r*k := by
  have hr : 0 ≤ r := (abs_nonneg p).trans hp
  calc
    |sectorDet p q v| ≤ |p*v.2|+|q*v.1| := abs_sub _ _
    _ = |p| * |v.2| + |q| * |v.1| := by simp only [abs_mul]
    _ ≤ r * |v.2| + r * |v.1| := add_le_add
      (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
    _ = r*(|v.1|+|v.2|) := by ring
    _ ≤ r*k := mul_le_mul_of_nonneg_left hv.1 hr

private theorem hole_index (f : Point →+ G) (k p q r : ℤ) (P : Point)
    (cover : GroupCover f k) (hp : 0 < p) (hp' : |p| ≤ r) (hq' : |q| ≤ r)
    (hker : f (p,q) = 0)
    (hprim : ∀ v : Point, f v = 0 → sectorDet p q v = 0 → ∃ j : ℤ, v = j • (p,q))
    (hole : ∀ j : ℤ, ¬ SectorBall k (P+j • (p,q))) :
    (Fintype.card G : ℤ) ≤ |sectorDet p q P| + r*k := by
  have surj : Function.Surjective f := fun z => by
    obtain ⟨v,_,hz⟩ := cover z
    exact ⟨v,hz⟩
  obtain ⟨X,hX,hfx⟩ := cover (f P)
  have hker' : f (P-X)=0 := by rw [map_sub, hfx, sub_self]
  have hd : sectorDet p q (P-X) ≠ 0 := by
    intro hz
    obtain ⟨j,hj⟩ := hprim (P-X) hker' hz
    have hEq : X = P+(-j) • (p,q) := by
      rw [neg_zsmul, ← sub_eq_add_neg, ← hj, sub_sub_cancel]
    exact hole (-j) (hEq ▸ hX)
  let W := P-X
  have hN := card_le_det f surj (a := p) (b := -q) (c := W.1) (d := -W.2) hp
    (by simpa using hker)
    (by rw [neg_neg,Prod.eta]; exact hker')
    (by
      have he : W.1*(-q)-p*(-W.2) = sectorDet p q W := by unfold sectorDet; ring
      rwa [he])
  have he : W.1*(-q)-p*(-W.2) = sectorDet p q P - sectorDet p q X := by
    unfold sectorDet
    change (P.1-X.1)*(-q)-p*(-(P.2-X.2)) = _
    ring
  rw [he] at hN
  calc
    (Fintype.card G : ℤ) ≤ |sectorDet p q P - sectorDet p q X| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hN
    _ ≤ |sectorDet p q P| + |sectorDet p q X| := abs_sub _ _
    _ ≤ |sectorDet p q P| + r*k := add_le_add le_rfl (det_rep_bound hp' hq' hX)

end Index

section RayBounds

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem positive_ray_bound (f : Point →+ G) (k p q : ℤ) (cover : GroupCover f k)
    (hp : 0 < p) (hpq : p ≤ q) (hsum : p+q ≤ k+2)
    (hker : f (p,q) = 0)
    (hprim : ∀ v : Point, f v = 0 → sectorDet p q v = 0 → ∃ j : ℤ, v = j • (p,q)) :
    8 * (Fintype.card G : ℤ) ≤ 9*k^2+22*k+9 := by
  let P : Point := (-(k-q+2),q-1)
  have hq : 1 ≤ q := by omega
  have hx : 0 ≤ k-q+2 := by omega
  have hole (j : ℤ) : ¬ SectorBall k (P+j • (p,q)) := by
    rintro ⟨hlen,hs⟩
    change |-(k-q+2)+j*p|+|q-1+j*q| ≤ k at hlen
    change 0 ≤ -(k-q+2)+j*p ∨ 0 ≤ q-1+j*q at hs
    by_cases hj : j < 0
    · have h₁ := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) hp.le
      have h₂ := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) (by omega : 0 ≤ q)
      rcases hs with hh | hh <;> nlinarith only [h₁,h₂,hx,hp,hh]
    · have hj' : 0 ≤ j := by omega
      nlinarith only [hlen, neg_le_abs (-(k-q+2)+j*p), le_abs_self (q-1+j*q),
        mul_nonneg hj' (show 0 ≤ q-p by omega)]
  have hc := hole_index f k p q q P cover hp
    (by simpa [abs_of_pos hp] using hpq) (by simp [abs_of_nonneg (by omega : 0 ≤ q)]) hker hprim hole
  have hd : 0 ≤ sectorDet p q P := by
    change 0 ≤ p*(q-1)-q*(-(k-q+2))
    nlinarith only [mul_nonneg hp.le (show 0 ≤ q-1 by omega), mul_nonneg (show 0 ≤ q by omega) hx]
  rw [abs_of_nonneg hd] at hc
  change (Fintype.card G : ℤ) ≤ p*(q-1)-q*(-(k-q+2))+q*k at hc
  have hm := mul_le_mul_of_nonneg_right (show p ≤ k+2-q by omega) (show 0 ≤ q-1 by omega)
  nlinarith only [hc,hm,sq_nonneg (4*q-3*k-5)]

private theorem cross_ray_bound (f : Point →+ G) (k p q : ℤ) (cover : GroupCover f k)
    (hp : 0 < p) (hq : 0 ≤ q) (hpq : q ≤ p) (htk : p+q ≤ k)
    (hker : f (p,-q) = 0)
    (hprim : ∀ v : Point, f v = 0 → sectorDet p (-q) v = 0 → ∃ j : ℤ, v = j • (p,-q)) :
    (Fintype.card G : ℤ) ≤ k^2+2*k := by
  let t := p+q
  let h := (2*k+1)/t
  let x := min (p-1) (k-h*q)
  let P : Point := (x,x-k-1)
  have ht : 0 < t := by dsimp [t]; omega
  have hk : 0 < k := by omega
  have htk' : t ≤ k := htk
  have hpT : p ≤ t := by dsimp [t]; omega
  have hh : 0 ≤ h := Int.ediv_nonneg (by omega) ht.le
  have hrel : (2*k+1)%t+h*t=2*k+1 := Int.emod_add_ediv_mul _ _
  have hht : h*t ≤ 2*k+1 := by linarith only [hrel, Int.emod_nonneg (2*k+1) ht.ne']
  have hnext : 2*k+1 < (h+1)*t := by
    nlinarith only [hrel, Int.emod_lt_of_pos (2*k+1) ht]
  have hhq : h*q ≤ k := by
    have haux : 0 ≤ t-2*q := by dsimp [t]; omega
    have he : 2*(h*q) ≤ 2*k+1 := by nlinarith only [hht,mul_nonneg hh haux]
    omega
  have hx0 : 0 ≤ x := le_min (by omega) (by omega)
  have hxp : x ≤ p-1 := min_le_left _ _
  have hxq : x ≤ k-h*q := min_le_right _ _
  have hole (j : ℤ) : ¬ SectorBall k (P+j • (p,-q)) := by
    rintro ⟨hlen,hs⟩
    change |x+j*p|+|x-k-1+j*(-q)| ≤ k at hlen
    change 0 ≤ x+j*p ∨ 0 ≤ x-k-1+j*(-q) at hs
    by_cases hj : 0 ≤ j
    · nlinarith only [hlen, le_abs_self (x+j*p), neg_le_abs (x-k-1+j*(-q)),
        mul_nonneg hj ht.le, show t=p+q by rfl]
    · have hj1 : j ≤ -1 := by omega
      have hpj := mul_le_mul_of_nonneg_right hj1 hp.le
      have hXneg : x+j*p < 0 := by nlinarith only [hxp,hpj]
      have hY : 0 ≤ x-k-1+j*(-q) := hs.resolve_left (not_le.mpr hXneg)
      have hJ : h+1 ≤ -j := by
        by_contra! hbad
        have hhJ := mul_le_mul_of_nonneg_right (show -j ≤ h by omega) hq
        nlinarith only [hY,hhJ,hxq]
      have hmul := mul_le_mul_of_nonneg_right hJ ht.le
      rw [abs_of_neg hXneg, abs_of_nonneg hY] at hlen
      have he : t=p+q := rfl
      nlinarith only [hlen,hmul,hnext,he]
  have hc := hole_index f k p (-q) p P cover hp (by simp [abs_of_pos hp])
    (by simpa [abs_of_nonneg hq] using hpq) hker hprim hole
  have hD : sectorDet p (-q) P = t*x-p*(k+1) := by
    dsimp [sectorDet,P,t]
    ring
  have hD' : t*x-p*(k+1) ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_left hxp ht.le
    have h₂ := mul_le_mul_of_nonneg_right htk' (show 0 ≤ p-1 by omega)
    nlinarith only [h₁,h₂,hk,hp]
  rw [hD,abs_of_nonpos hD'] at hc
  have hc' : (Fintype.card G : ℤ) ≤ 2*p*k+p-t*x := by linarith only [hc]
  rcases min_choice (p-1) (k-h*q) with he | he
  · change x=p-1 at he
    have hpt := mul_le_mul_of_nonneg_right hpT (show 0 ≤ 2*k-t by omega)
    rw [he] at hc'
    nlinarith only [hc',hpt,hpT,htk',sq_nonneg (k-t)]
  · change x=k-h*q at he
    have hhqt := mul_le_mul_of_nonneg_left hht hq
    have hkk := mul_le_mul_of_nonneg_left htk' hk.le
    have he' : t=p+q := rfl
    rw [he] at hc'
    nlinarith only [hc',hhqt,hkk,htk',he',hk]

end RayBounds

section Assembly

variable {G : Type*} [AddCommGroup G] [Fintype G]

private def swapPoint : Point →+ Point where
  toFun v := (v.2,v.1)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype G] in
private theorem swap_cover {f : Point →+ G} {k : ℤ} (hc : GroupCover f k) :
    GroupCover (f.comp swapPoint) k := by
  intro z
  obtain ⟨v,hv,hz⟩ := hc z
  refine ⟨(v.2,v.1), ?_, hz⟩
  simpa only [SectorBall, add_comm, or_comm] using hv

private theorem from_positive (f : Point →+ G) (k a b : ℤ)
    (hc : GroupCover f k)
    (ha : 0 < a) (hab : a ≤ b) (hs : a+b ≤ k+2) (hker : f (a,b)=0) :
    8*(Fintype.card G : ℤ) ≤ 9*k^2+22*k+9 := by
  obtain ⟨p,q,hp,hpq,⟨j,hj,ha',hb'⟩,hprim⟩ := primitive_in_line f a b ha hker
  have hj' : 0 < j := by omega
  have hppq : p ≤ q := by
    by_contra! h
    have hmul := mul_lt_mul_of_pos_left h hj'
    linarith only [hmul,ha',hb',hab]
  have hmul := mul_le_mul_of_nonneg_right hj (show 0 ≤ p+q by omega)
  have hsum : p+q ≤ k+2 := by nlinarith only [hmul,ha',hb',hs]
  exact positive_ray_bound f k p q hc hp hppq hsum hpq hprim

private theorem from_cross (f : Point →+ G) (k a b : ℤ)
    (hc : GroupCover f k) (ha : 0 < a) (hb : 0 ≤ b) (hab : b ≤ a)
    (hs : a+b ≤ k) (hker : f (a,-b)=0) :
    8*(Fintype.card G : ℤ) ≤ 9*k^2+22*k+9 := by
  obtain ⟨p,v,hp,hpv,⟨j,hj,ha',hb'⟩,hprim⟩ := primitive_in_line f a (-b) ha hker
  have hj' : 0 < j := by omega
  let q := -v
  have hqv : -q = v := by simp [q]
  have hb'' : b = j*q := by dsimp [q]; nlinarith only [hb']
  have hq : 0 ≤ q := by
    by_contra! h
    have hmul := mul_neg_of_pos_of_neg hj' h
    linarith only [hmul,hb'',hb]
  have hqp : q ≤ p := by
    by_contra! h
    have hmul := mul_lt_mul_of_pos_left h hj'
    linarith only [hmul,ha',hb'',hab]
  have hmul := mul_le_mul_of_nonneg_right hj (show 0 ≤ p+q by omega)
  have hsum : p+q ≤ k := by nlinarith only [hmul,ha',hb'',hs]
  have hbound := cross_ray_bound f k p q hc hp hq hqp hsum (by rwa [hqv])
    (by rwa [hqv])
  have hk : 0 ≤ k := by omega
  nlinarith only [hbound,hk,sq_nonneg k]

private theorem from_quadrants (f : Point →+ G) (k x y : ℤ)
    (hc : GroupCover f k)
    (hx : 0 ≤ x) (hlen : |x|+|y|≤k) (hker : f (x+1,y+1)=0) :
    8*(Fintype.card G : ℤ) ≤ 9*k^2+22*k+9 := by
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hx,abs_of_nonneg hy] at hlen
    by_cases hxy : x ≤ y
    · exact from_positive f k (x+1) (y+1) hc (by omega) (by omega) (by omega) hker
    · exact from_positive (f.comp swapPoint) k (y+1) (x+1) (swap_cover hc)
        (by omega) (by omega) (by omega) hker
  · have hy' : y ≤ -1 := by omega
    rw [abs_of_nonneg hx,abs_of_nonpos (by omega : y≤0)] at hlen
    by_cases hxy : -(y+1) ≤ x+1
    · refine from_cross f k (x+1) (-(y+1)) hc (by omega) (by omega) hxy (by omega) ?_
      simpa only [neg_neg] using hker
    · have hswap : (f.comp swapPoint) (-(y+1),-(x+1))=0 := by
        change f (-(x+1),-(y+1))=0
        have hn : (-(x+1),-(y+1)) = -( (x+1,y+1) : Point) := rfl
        rw [hn,map_neg,hker,neg_zero]
      exact from_cross (f.comp swapPoint) k (-(y+1)) (x+1) (swap_cover hc)
        (by omega) (by omega) (by omega) (by omega) hswap

/-- An order bound for a finite abelian group covered by the three-sector
ball. Dividing by eight and rounding down gives the sharp integer bound. -/
theorem group_cover_upper (f : Point →+ G) (k : ℤ) (hc : GroupCover f k) :
    8*(Fintype.card G : ℤ) ≤ 9*k^2+22*k+9 := by
  obtain ⟨⟨x,y⟩, hB, hval⟩ := hc (f (-1,-1))
  have hker : f (x+1,y+1) = 0 := by
    have he : ((x+1,y+1) : Point) = (x,y)-(-1,-1) := by
      apply Prod.ext <;> simp
    rw [he,map_sub,hval,sub_self]
  change |x|+|y| ≤ k ∧ (0≤x ∨ 0≤y) at hB
  rcases hB.2 with hx | hy
  · exact from_quadrants f k x y hc hx hB.1 hker
  · exact from_quadrants (f.comp swapPoint) k y x (swap_cover hc) hy
      (by simpa only [add_comm] using hB.1) hker

theorem group_cover_even_upper (f : Point →+ G) (k : ℤ)
    (hk : k%2=0) (hc : GroupCover f k) :
    8*(Fintype.card G : ℤ) ≤ 9*k^2+22*k+8 := by
  have h := group_cover_upper f k hc
  let s := k/4
  have hs : k=4*s ∨ k=4*s+2 := by dsimp [s]; omega
  have hd : ∃ n : ℤ, 9*k^2+22*k+8=8*n := by
    rcases hs with he | he
    · exact ⟨18*s^2+11*s+1, by rw [he]; ring⟩
    · exact ⟨18*s^2+29*s+11, by rw [he]; ring⟩
  obtain ⟨n,hn⟩ := hd
  omega

#print axioms group_cover_upper
#print axioms group_cover_even_upper

end Assembly

end ThreeQuarter
