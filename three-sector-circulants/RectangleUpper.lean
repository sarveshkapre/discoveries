module

public import Mathlib

@[expose] public section

namespace MixedChordalRing

open Finset
open scoped Classical

abbrev Point := ℤ × ℤ

noncomputable def box (a b : ℤ) : Finset Point := Ico (0 : ℤ) a ×ˢ Ico (0 : ℤ) b

theorem mem_box {a b : ℤ} {p : Point} : p ∈ box a b ↔
    0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b := by
  simp [box, and_assoc]

theorem box_card (a b : ℤ) : (box a b).card = a.toNat * b.toNat := by
  simp [box, Int.card_Ico]

variable {G : Type*} [AddCommGroup G] [Fintype G]

def projection (u v : G) : Point →+ G where
  toFun p := p.1 • u + p.2 • v
  map_zero' := by simp
  map_add' p q := by
    change (p.1+q.1) • u + (p.2+q.2) • v = _
    simp only [add_zsmul]
    ac_rfl

noncomputable def kernelPairs (f : Point →+ G) (r : ℤ) : Finset Point :=
  (Icc (1 : ℤ) r ×ˢ Icc (1 : ℤ) r).filter (fun p => f (p.1,-p.2) = 0)

omit [Fintype G] in
theorem mem_kernelPairs {f : Point →+ G} {r : ℤ} {p : Point} : p ∈ kernelPairs f r ↔
    1 ≤ p.1 ∧ p.1 ≤ r ∧ 1 ≤ p.2 ∧ p.2 ≤ r ∧ f (p.1,-p.2) = 0 := by
  simp [kernelPairs, and_assoc]

theorem exterior_le_kernel (f : Point →+ G) (r : ℤ)
    (hA : ∀ z : G, ∃ p ∈ box (r+1) r, f p = z)
    (hB : ∀ z : G, ∃ p ∈ box r (r+1), f p = z) :
    Fintype.card G ≤ ((box r r).image f).card + (kernelPairs f r).card := by
  classical
  let M := univ \ (box r r).image f
  have hnone (z : M) : (z : G) ∉ (box r r).image f := (mem_sdiff.mp z.property).2
  have hy (z : M) : ∃ y : ℤ, 0 ≤ y ∧ y < r ∧ f (r,y) = z := by
    obtain ⟨⟨a,b⟩, hp, h⟩ := hA (z : G)
    obtain ⟨h0,ha,h1,hb⟩ := mem_box.mp hp
    have ha' : a = r := by
      by_contra hn
      exact hnone z (mem_image.mpr ⟨(a,b), mem_box.mpr ⟨h0, by dsimp at ha; omega, h1, hb⟩, h⟩)
    exact ⟨b,h1,hb,ha' ▸ h⟩
  have hx (z : M) : ∃ x : ℤ, 0 ≤ x ∧ x < r ∧ f (x,r) = z := by
    obtain ⟨⟨a,b⟩, hp, h⟩ := hB (z : G)
    obtain ⟨h0,ha,h1,hb⟩ := mem_box.mp hp
    have hb' : b = r := by
      by_contra hn
      exact hnone z (mem_image.mpr ⟨(a,b), mem_box.mpr ⟨h0, ha, h1, by dsimp at hb; omega⟩, h⟩)
    exact ⟨a,h0,ha,hb' ▸ h⟩
  choose x hx0 hxr hxz using hx
  choose y hy0 hyr hyz using hy
  let e : M → (kernelPairs f r) := fun z => ⟨(r-x z,r-y z), mem_kernelPairs.mpr (by
    refine ⟨by dsimp; have := hxr z; omega, by dsimp; have := hx0 z; omega,
      by dsimp; have := hyr z; omega, by dsimp; have := hy0 z; omega, ?_⟩
    change f (r-x z,-(r-y z)) = 0
    have he : (r-x z,-(r-y z)) = (r,y z) - (x z,r) := by
      apply Prod.ext <;> simp
    rw [he, map_sub, hxz z, hyz z, sub_self])⟩
  have hi : Function.Injective e := by
    intro z z' h
    have hy' := congrArg (fun p : kernelPairs f r => p.val.2) h
    change r-y z = r-y z' at hy'
    have he : y z = y z' := by omega
    apply Subtype.ext
    rw [← hyz z, ← hyz z', he]
  have hc := Fintype.card_le_of_injective e hi
  simp only [Fintype.card_coe] at hc
  dsimp [M] at hc
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hc
  omega

private theorem card_le_of_rect_periods (f : Point →+ G) (surj : Function.Surjective f)
    {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hA : f (a,c) = 0) (hB : f (0,b) = 0) :
    Fintype.card G ≤ a.toNat * b.toNat := by
  classical
  have him : (box a b).image f = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨⟨x,y⟩,hxy⟩ := surj z
    let y' := y - (x/a)*c
    let p : Point := (x%a,y')
    have hp : p = (x,y) - (x/a) • (a,c) := by
      apply Prod.ext
      · change x%a = x - (x/a)*a
        have h := Int.emod_add_ediv_mul x a
        omega
      · rfl
    have hfp : f p = z := by rw [hp,map_sub,map_zsmul,hA,zsmul_zero,sub_zero,hxy]
    let q : Point := (x%a,y'%b)
    have hq : q = p - (y'/b) • (0,b) := by
      apply Prod.ext
      · change x%a = x%a - (y'/b)*0
        simp
      · change y'%b = y' - (y'/b)*b
        have h := Int.emod_add_ediv_mul y' b
        omega
    refine mem_image.mpr ⟨q, mem_box.mpr ⟨Int.emod_nonneg _ (ne_of_gt ha), Int.emod_lt_of_pos _ ha,
      Int.emod_nonneg _ (ne_of_gt hb), Int.emod_lt_of_pos _ hb⟩, ?_⟩
    rw [hq,map_sub,map_zsmul,hB,zsmul_zero,sub_zero,hfp]
  have h := card_image_le (s:=box a b) (f:=f)
  rwa [him,card_univ,box_card] at h

theorem card_le_det (f : Point →+ G) (surj : Function.Surjective f)
    {a b c d : ℤ} (ha : 0 < a) (hA : f (a,-b) = 0) (hB : f (c,-d) = 0)
    (hdet : c*b-a*d ≠ 0) : Fintype.card G ≤ (c*b-a*d).natAbs := by
  let g := Int.gcd a c
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left c (ne_of_gt ha)
  obtain ⟨A,hA'⟩ := Int.gcd_dvd_left a c
  obtain ⟨C,hC'⟩ := Int.gcd_dvd_right a c
  change a = (g:ℤ)*A at hA'
  change c = (g:ℤ)*C at hC'
  let α := Int.gcdA a c
  let β := Int.gcdB a c
  let h : ℤ := α*(-b)+β*(-d)
  let v : ℤ := A*(-d)-C*(-b)
  have hH : ((g:ℤ),h) = α • (a,-b) + β • (c,-d) := by
    apply Prod.ext
    · change (g:ℤ) = α*a+β*c
      simpa [g,α,β,mul_comm] using Int.gcd_eq_gcd_ab a c
    · rfl
  have hV : (0,v) = A • (c,-d) - C • (a,-b) := by
    apply Prod.ext
    · change (0:ℤ) = A*c-C*a
      linear_combination -A*hC' + C*hA'
    · rfl
  have hh : f ((g:ℤ),h) = 0 := by rw [hH, map_add, map_zsmul, map_zsmul, hA, hB]; simp
  have hv : f (0,v) = 0 := by rw [hV, map_sub, map_zsmul, map_zsmul, hA, hB]; simp
  have he : (g:ℤ)*v = c*b-a*d := by
    change (g:ℤ)*(A*(-d)-C*(-b)) = c*b-a*d
    linear_combination d*hA' - b*hC'
  have hv0 : v ≠ 0 := by intro hzero; simp [hzero] at he; exact hdet he.symm
  have haV : f (0,(v.natAbs:ℤ)) = 0 := by
    by_cases hnn : 0 ≤ v
    · simpa [Int.natAbs_of_nonneg hnn] using hv
    · have hneg : (v.natAbs:ℤ) = -v := by rw [Int.natCast_natAbs,abs_of_nonpos (by omega)]
      rw [hneg]
      have heq : ((0:ℤ),-v) = -((0:ℤ),v) := by simp
      rw [heq,map_neg,hv,neg_zero]
  have hm := card_le_of_rect_periods f surj (show 0 < (g:ℤ) by exact_mod_cast hg)
    (show 0 < (v.natAbs:ℤ) by exact_mod_cast Int.natAbs_pos.mpr hv0) hh haV
  have hc := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hc
  rwa [Int.toNat_natCast, Int.toNat_natCast, hc] at hm

private theorem kernel_collinear (f : Point →+ G) (surj : Function.Surjective f) (r : ℕ)
    (hbig : r^2+1 < Fintype.card G) {p q : Point} (hp : p ∈ kernelPairs f r) (hq : q ∈ kernelPairs f r) :
    p.1*q.2 = p.2*q.1 := by
  obtain ⟨pa,pa',pb,pb',hfp⟩ := mem_kernelPairs.mp hp
  obtain ⟨qa,qa',qb,qb',hfq⟩ := mem_kernelPairs.mp hq
  by_contra hne
  have hdet : q.1*p.2-p.1*q.2 ≠ 0 := by intro h; apply hne; nlinarith only [h]
  have h := card_le_det f surj (show 0 < p.1 by omega) hfp hfq hdet
  have hpq0 : 0 < p.1*q.2 := mul_pos (by omega) (by omega)
  have hqp0 : 0 < q.1*p.2 := mul_pos (by omega) (by omega)
  have hpq : p.1*q.2 ≤ (r:ℤ)^2 := by
    calc
      p.1*q.2 ≤ (r:ℤ)*q.2 := mul_le_mul_of_nonneg_right pa' (by omega)
      _ ≤ (r:ℤ)*(r:ℤ) := mul_le_mul_of_nonneg_left qb' (by positivity)
      _ = _ := by ring
  have hqp : q.1*p.2 ≤ (r:ℤ)^2 := by
    calc
      q.1*p.2 ≤ (r:ℤ)*p.2 := mul_le_mul_of_nonneg_right qa' (by omega)
      _ ≤ (r:ℤ)*(r:ℤ) := mul_le_mul_of_nonneg_left pb' (by positivity)
      _ = _ := by ring
  have ha : ((q.1*p.2-p.1*q.2).natAbs : ℤ) < (r:ℤ)^2 := by
    by_cases ht : 0 ≤ q.1*p.2-p.1*q.2
    · rw [Int.natAbs_of_nonneg ht]; omega
    · rw [Int.natCast_natAbs,abs_of_nonpos (by omega : q.1*p.2-p.1*q.2 ≤ 0)]; omega
  have hb : (q.1*p.2-p.1*q.2).natAbs < r^2 := by exact_mod_cast ha
  omega

omit [Fintype G] in
theorem kernel_multiple (f : Point →+ G) (r : ℤ) {p q : Point}
    (hp : p ∈ kernelPairs f r) (hq : q ∈ kernelPairs f r)
    (hmin : ∀ q ∈ kernelPairs f r, p.1 ≤ q.1)
    (hcol : p.1*q.2 = p.2*q.1) :
    q.1 = (q.1/p.1)*p.1 ∧ q.2 = (q.1/p.1)*p.2 := by
  obtain ⟨pa,pa',pb,pb',hfp⟩ := mem_kernelPairs.mp hp
  obtain ⟨qa,qa',qb,qb',hfq⟩ := mem_kernelPairs.mp hq
  let k := q.1/p.1
  let a := q.1-k*p.1
  let b := q.2-k*p.2
  have ha : 0 ≤ a ∧ a < p.1 := by
    have hrem := Int.emod_add_ediv_mul q.1 p.1
    have hnon := Int.emod_nonneg q.1 (show p.1 ≠ 0 by omega)
    have hlt := Int.emod_lt_of_pos q.1 (show 0 < p.1 by omega)
    dsimp [a,k]
    omega
  have hab : p.1*b = p.2*a := by
    dsimp [a,b]
    linear_combination hcol
  by_cases haz : a = 0
  · have hbz : b = 0 := by
      have h := hab
      rw [haz, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (by omega)
    dsimp [a,b,k] at haz hbz
    omega
  · have hapos : 0 < a := by omega
    have hbpos : 0 < b := (mul_pos_iff_of_pos_left (show 0 < p.1 by omega)).mp (by
      rw [hab]; exact mul_pos (by omega) hapos)
    have hb' : b < p.2 := by
      have hlt : p.2*a < p.2*p.1 := mul_lt_mul_of_pos_left ha.2 (by omega)
      have hb'' : p.1*b < p.1*p.2 := by rw [hab,mul_comm p.1 p.2]; exact hlt
      exact lt_of_mul_lt_mul_left hb'' (by omega)
    have he : (a,-b) = (q.1,-q.2) - k • (p.1,-p.2) := by
      apply Prod.ext
      · rfl
      · change -(q.2-k*p.2) = -q.2-k*(-p.2)
        ring
    have hf : f (a,-b) = 0 := by rw [he,map_sub,map_zsmul,hfp,hfq,zsmul_zero,sub_self]
    have hmem : (a,b) ∈ kernelPairs f r := mem_kernelPairs.mpr ⟨by dsimp; omega, by dsimp; omega,
      by dsimp; omega, by dsimp; omega, hf⟩
    have hle : p.1 ≤ a := hmin (a,b) hmem
    omega

theorem card_le_of_quotients (S : Finset Point) (q : Point → ℤ) (M : ℤ)
    (hM : 0 ≤ M) (inj : Set.InjOn q ↑S) (bound : ∀ p ∈ S, 1 ≤ q p ∧ q p ≤ M) : (S.card : ℤ) ≤ M := by
  have hsub : S.image q ⊆ Icc (1:ℤ) M := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_Icc.mpr (bound a ha)
  have h := card_le_card hsub
  rw [card_image_of_injOn inj] at h
  have h' : (S.card : ℤ) ≤ ((Icc (1:ℤ) M).card : ℤ) := by exact_mod_cast h
  rw [Int.card_Icc_of_le (a:=1) (b:=M) (by omega)] at h'
  omega

omit [Fintype G] in
theorem square_image_reduce (f : Point →+ G) (r a b : ℤ)
    (ha : 1 ≤ a ∧ a ≤ r) (hb : 1 ≤ b ∧ b ≤ r) (hp : f (a,-b) = 0) :
    (((box r r).image f).card : ℤ) ≤ r^2-(r-a)*(r-b) := by
  classical
  let S := box r r
  let D := Ico a r ×ˢ Ico 0 (r-b)
  have hsub : D ⊆ S := by
    intro p h
    simp only [D,mem_product,mem_Ico] at h
    exact mem_box.mpr ⟨by omega,h.1.2,h.2.1,by omega⟩
  have him : (S \ D).image f = S.image f := by
    apply subset_antisymm (image_subset_image sdiff_subset)
    intro z hz
    obtain ⟨p,hpS,hfz⟩ := mem_image.mp hz
    let T := S.filter (fun q => f q = z)
    obtain ⟨q,hq,hmin⟩ := exists_min_image T Prod.fst ⟨p,mem_filter.mpr ⟨hpS,hfz⟩⟩
    rcases mem_filter.mp hq with ⟨hqS,hqz⟩
    refine mem_image.mpr ⟨q,mem_sdiff.mpr ⟨hqS,?_⟩,hqz⟩
    intro hqD
    simp only [D,mem_product,mem_Ico] at hqD
    have hq' : q-(a,-b) ∈ T := mem_filter.mpr ⟨mem_box.mpr (by
      change 0 ≤ q.1-a ∧ q.1-a < r ∧ 0 ≤ q.2-(-b) ∧ q.2-(-b) < r
      omega), by rw [map_sub,hp,sub_zero,hqz]⟩
    have hm : q.1 ≤ q.1-a := hmin _ hq'
    omega
  have hD : (D.card : ℤ) = (r-a)*(r-b) := by
    simp only [D,card_product,Nat.cast_mul]
    rw [Int.card_Ico_of_le (a:=a) (b:=r) ha.2,
      Int.card_Ico_of_le (a:=0) (b:=r-b) (by omega),sub_zero]
  have hS : (S.card : ℤ) = r^2 := by
    dsimp [S]
    rw [box_card,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ r),pow_two]
  have hn := card_image_le (s:=S \ D) (f:=f)
  rw [him,card_sdiff_of_subset hsub] at hn
  have hc : ((S.image f).card : ℤ) ≤ ((S.card-D.card : ℕ) : ℤ) := by exact_mod_cast hn
  rw [Int.ofNat_sub (card_le_card hsub),hS,hD] at hc
  exact hc

-- A least-first-coordinate kernel vector generates an eligible ray.
-- The number of its eligible points is bounded in each coordinate.
omit [Fintype G] in
theorem kernel_ray_bounds (f : Point →+ G) (r : ℤ) {p : Point}
    (hp : p ∈ kernelPairs f r) (hmin : ∀ q ∈ kernelPairs f r, p.1 ≤ q.1)
    (hcol : ∀ q ∈ kernelPairs f r, p.1*q.2 = p.2*q.1) :
    ((kernelPairs f r).card : ℤ)*p.1 ≤ r ∧ ((kernelPairs f r).card : ℤ)*p.2 ≤ r := by
  classical
  let K := kernelPairs f r
  obtain ⟨ha,ha',hb,hb',hfp⟩ := mem_kernelPairs.mp hp
  have hm (q : Point) (hq : q ∈ K) : q.1 = (q.1/p.1)*p.1 ∧ q.2 = (q.1/p.1)*p.2 :=
    kernel_multiple f r hp hq hmin (hcol q hq)
  let qval : Point → ℤ := fun q => q.1/p.1
  have hi : Set.InjOn qval ↑K := by
    intro a ha' b hb' he
    rcases hm a ha' with ⟨ha₁,ha₂⟩
    rcases hm b hb' with ⟨hb₁,hb₂⟩
    change a.1/p.1 = b.1/p.1 at he
    exact Prod.ext (ha₁.trans ((congrArg (fun n => n*p.1) he).trans hb₁.symm))
      (ha₂.trans ((congrArg (fun n => n*p.2) he).trans hb₂.symm))
  have hpos (q : Point) (hq : q ∈ K) : 1 ≤ qval q := by
    rcases hm q hq with ⟨hqx,_⟩
    have hqpos := (mem_kernelPairs.mp hq).1
    change 1 ≤ q.1/p.1
    by_contra! hn
    have hn' : q.1/p.1 ≤ 0 := by omega
    have hh := mul_nonpos_of_nonpos_of_nonneg hn' (show 0 ≤ p.1 by omega)
    omega
  have hxa : (K.card:ℤ)*p.1 ≤ r := by
    refine (Int.le_ediv_iff_mul_le (by omega)).mp (card_le_of_quotients K qval (r/p.1)
      (Int.ediv_nonneg (by omega) (by omega)) hi ?_)
    intro q hq
    refine ⟨hpos q hq, (Int.le_ediv_iff_mul_le (by omega)).mpr ?_⟩
    change (q.1/p.1)*p.1 ≤ r
    rw [← (hm q hq).1]
    exact (mem_kernelPairs.mp hq).2.1
  have hyb : (K.card:ℤ)*p.2 ≤ r := by
    refine (Int.le_ediv_iff_mul_le (by omega)).mp (card_le_of_quotients K qval (r/p.2)
      (Int.ediv_nonneg (by omega) (by omega)) hi ?_)
    intro q hq
    refine ⟨hpos q hq, (Int.le_ediv_iff_mul_le (by omega)).mpr ?_⟩
    change (q.1/p.1)*p.2 ≤ r
    rw [← (hm q hq).2]
    exact (mem_kernelPairs.mp hq).2.2.2.1
  exact ⟨hxa,hyb⟩

/-- If both complementary rectangles cover the finite quotient, its order is
at most one more than the cardinality of their common square. -/
theorem rectangle_cover_upper (u v : G) (r : ℕ) (hr : 2 ≤ r)
    (hA : ∀ z : G, ∃ i ≤ r, ∃ j < r, i • u + j • v = z)
    (hB : ∀ z : G, ∃ i < r, ∃ j ≤ r, i • u + j • v = z) : Fintype.card G ≤ r^2+1 := by
  classical
  let f := projection u v
  have hA' : ∀ z : G, ∃ p ∈ box ((r:ℤ)+1) (r:ℤ), f p = z := by
    intro z
    obtain ⟨i,hi,j,hj,h⟩ := hA z
    exact ⟨((i:ℤ),(j:ℤ)),mem_box.mpr (by dsimp; omega),by simpa [f,projection] using h⟩
  have hB' : ∀ z : G, ∃ p ∈ box (r:ℤ) ((r:ℤ)+1), f p = z := by
    intro z
    obtain ⟨i,hi,j,hj,h⟩ := hB z
    exact ⟨((i:ℤ),(j:ℤ)),mem_box.mpr (by dsimp; omega),by simpa [f,projection] using h⟩
  have surj : Function.Surjective f := fun z => by obtain ⟨p,_,hp⟩ := hA' z; exact ⟨p,hp⟩
  let K := kernelPairs f r
  have hext : Fintype.card G ≤ ((box (r:ℤ) r).image f).card + K.card :=
    exterior_le_kernel f r hA' hB'
  by_contra! hbig
  have hs : ((box (r:ℤ) r).image f).card ≤ r^2 := by
    simpa [box_card,pow_two] using (card_image_le (s:=box (r:ℤ) r) (f:=f))
  have hg : 2 ≤ K.card := by omega
  obtain ⟨p,hp,hmin⟩ := exists_min_image K Prod.fst (card_pos.mp (by omega))
  obtain ⟨ha,ha',hb,hb',hfp⟩ := mem_kernelPairs.mp hp
  obtain ⟨hxa,hyb⟩ := kernel_ray_bounds f r hp hmin
    (fun q hq => kernel_collinear f surj r hbig hp hq)
  have hg' : (2:ℤ) ≤ (K.card:ℤ) := by exact_mod_cast hg
  have hbounda : (K.card:ℤ)-1 ≤ (r:ℤ)-p.1 := by
    nlinarith only [hxa, mul_nonneg (show 0 ≤ (K.card:ℤ)-1 by omega) (show 0 ≤ p.1-1 by omega)]
  have hboundb : (K.card:ℤ)-1 ≤ (r:ℤ)-p.2 := by
    nlinarith only [hyb, mul_nonneg (show 0 ≤ (K.card:ℤ)-1 by omega) (show 0 ≤ p.2-1 by omega)]
  have hprod : ((K.card:ℤ)-1)^2 ≤ ((r:ℤ)-p.1)*((r:ℤ)-p.2) := by
    rw [pow_two]
    exact mul_le_mul hbounda hboundb (by omega) (by omega)
  have hcover : (Fintype.card G : ℤ) ≤ (((box (r:ℤ) r).image f).card : ℤ) + K.card := by exact_mod_cast hext
  have hbig' : (r:ℤ)^2+1 < (Fintype.card G : ℤ) := by exact_mod_cast hbig
  have hred := square_image_reduce f r p.1 p.2 ⟨ha,ha'⟩ ⟨hb,hb'⟩ hfp
  have hh := mul_nonneg (show 0 ≤ (K.card:ℤ)-1 by omega) (show 0 ≤ (K.card:ℤ)-2 by omega)
  nlinarith only [hcover,hred,hbig',hprod,hh]

#print axioms rectangle_cover_upper

end MixedChordalRing
