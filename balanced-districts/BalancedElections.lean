module

public import A380377
public import A380383
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# Balanced elections in a square-root interval

Identify the two original formal models by mapping entire lists. A pair of
short integer parameters then distinguishes all small-surplus electorates
in one interval between consecutive square roots.
-/

namespace LastEven

open Real Filter Topology Finset

/-- The two records have exactly the same semantics, including ties. -/
theorem feasible_iff (n V : ℕ) : feasible n V ↔ BalancedVote.feasible n V := by
  constructor
  · rintro ⟨d,xs,hd,hx,hn,hv,hs⟩
    let f (x : District) : BalancedVote.District := ⟨x.size, x.votes⟩
    refine ⟨d, xs.map f, hd, ?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x,hx',rfl⟩ := List.mem_map.1 hy
      exact hx x hx'
    · rw [List.map_map]; exact hn
    · rw [List.map_map]; exact hv
    · rw [List.map_map]; exact hs
  · rintro ⟨d,xs,hd,hx,hn,hv,hs⟩
    let f (x : BalancedVote.District) : District := ⟨x.size, x.votes⟩
    refine ⟨d, xs.map f, hd, ?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x,hx',rfl⟩ := List.mem_map.1 hy
      exact hx x hx'
    · rw [List.map_map]; exact hn
    · rw [List.map_map]; exact hv
    · rw [List.map_map]; exact hs

lemma same_minimum : a = BalancedVote.a := by
  funext n
  unfold a BalancedVote.a
  congr 1
  exact Set.ext (feasible_iff n)

theorem cost_limit :
    Tendsto (fun n => ((a n : ℝ) - (n : ℝ)/4) / √n) atTop (𝓝 (√2/4)) := by
  rw [same_minimum]
  exact BalancedVote.limit

theorem envelope {n : ℕ} (hn : 0 < n) :
    1 + √(2 * (n : ℝ) + 1) ≤ 4 * (a n : ℝ) - n := by
  have h := (floor_and_rigidity hn (attained hn)).1
  have h0 : n+1 ≤ 4 * a n := by
    by_contra! hg
    rw [Nat.sub_eq_zero_of_le hg.le, zero_pow (by decide : 2 ≠ 0)] at h
    omega
  have he : 2 * (n : ℝ) + 1 ≤ ((4*a n - (n+1) : ℕ) : ℝ)^2 := by exact_mod_cast h
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq (Nat.cast_nonneg _), Nat.cast_sub h0] at hs
  push_cast at hs
  linarith

/-- We only need a fourth-root estimate for the upper envelope. -/
theorem upper {n : ℕ} (hn : 131072 ≤ n) :
    4 * (a n : ℝ) - n ≤ √2 * √n + 11 + 16 * √(√n) := by
  rw [same_minimum]
  exact BalancedVote.upper hn

/-- The first coordinate is |u − 2v|. The second stores e − g shifted by D. -/
private def encodes (z D n : ℕ) (c : Fin (Nat.sqrt (3*z*D)+1) × Fin (2*D+1)) : Prop :=
  ∃ x : ℤ, (z : ℤ) ≤ x ∧
    2*(n : ℤ) + 1 + (c.1.val : ℤ)^2 = x^2 + 2*((c.2.val : ℤ)-D)

private lemma root_lower {x z D e g n b : ℤ} (hz : 27 ≤ z) (hD : D ≤ z)
    (hx : 0 ≤ x) (hg : 0 ≤ g) (hn : z^2 ≤ 2*n)
    (hl : x + 3*e + g ≤ z + D) (ht : 2*n+1+b^2 = x^2 + 2*(e-g)) : z ≤ x := by
  by_contra! h
  have h1 : (z-x)*z ≤ z^2-x^2 := by nlinarith
  have h2 : z ≤ (z-x)*z := by nlinarith
  have h3 : 27*(z-x) ≤ (z-x)*z := by nlinarith
  linarith only [h1,h2,h3,ht,hn,hl,hD,hg,hz,sq_nonneg b]

private theorem small_code {z D n : ℕ} (hz : 27 ≤ z) (hD : D ≤ z)
    (hn : z^2 ≤ 2*n) (hl : 4*a n ≤ n+1+z+D) : ∃ c, encodes z D n c := by
  have hn' : 342 < n := by nlinarith
  obtain ⟨d,xs,hd,hx,hp,hv,hs⟩ := attained (by omega : 0 < n)
  have ho : ¬Even xs.length :=
    fun he => hn'.not_ge (last n ⟨d,xs,hd,hx,hp,hv,hs,he⟩)
  obtain ⟨u,v,e,g,hu,hv,he,hg,_,hc,hN⟩ := odd_parameters hd hx hp hv hs ho
  let x := u+2*v-1
  let b := u-2*v
  have h1 : x+3*e+g = 4*(a n:ℤ)-n-1 := by unfold x; rw [hc,hN]; ring
  have h2 : 2*(n:ℤ)+1+b^2 = x^2+2*(e-g) := by unfold x b; rw [hN]; ring
  have h3 : (z:ℤ)^2 ≤ 2*(n:ℤ) := by exact_mod_cast hn
  have h4 : x+3*e+g ≤ (z:ℤ)+D := by omega
  have hx' : (z:ℤ) ≤ x := root_lower (by omega) (by omega) (by unfold x; omega) hg h3 h4 h2
  have hs' : b^2 ≤ (z:ℤ)^2+2*(z:ℤ)*D+(D:ℤ)^2-2*n-1 := by
    have htop := pow_le_pow_left₀ (show 0 ≤ x+3*e+g by omega) h4 2
    have hsq := (odd_square hu hv he hg hc hN).2
    rw [h1] at htop
    unfold b
    linarith only [htop,hsq,he,hg]
  have hb : b^2 ≤ 3*(z:ℤ)*D := by
    have hg' := mul_le_mul_of_nonneg_right (show (D:ℤ) ≤ z by omega) (Int.natCast_nonneg D)
    linarith only [h3,hs',hg']
  have hab : ((b.natAbs : ℕ) : ℤ)^2 = b^2 := by rw [Int.natCast_natAbs, sq_abs]
  have hnat : b.natAbs^2 ≤ 3*z*D := by rw [← hab] at hb; exact_mod_cast hb
  let y := (e-g+(D:ℤ)).toNat
  have hy : (y:ℤ) = e-g+D := Int.toNat_of_nonneg (by omega)
  exact ⟨(⟨b.natAbs,Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by simpa only [sq] using hnat))⟩,
    ⟨y,by omega⟩),x,hx',by dsimp; rw [hab,hy]; linarith only [h2]⟩

private lemma separated {x y z n m : ℤ} (hz : 0 ≤ z) (hx : z ≤ x)
    (hn : z^2 ≤ 2*n) (hM : 2*m < (z+1)^2) (he : 2*(m-n) = y^2-x^2) : y ≤ x := by
  by_contra! h
  have h1 : x^2 + 2*z + 1 ≤ y^2 := by nlinarith
  linarith

/-- A bound for every small-surplus subset of one square-root interval. -/
theorem count_near {z D : ℕ} (hz : 27 ≤ z) (hD : D ≤ z) (s : Finset ℕ)
    (h : ∀ n ∈ s, z^2 ≤ 2*n ∧ 2*n < (z+1)^2 ∧ 4*a n ≤ n+1+z+D) :
    s.card ≤ (Nat.sqrt (3*z*D)+1) * (2*D+1) := by
  classical
  have hc : ∀ n : ↥s, ∃ c, encodes z D n.val c := fun n =>
    small_code hz hD (h n n.property).1 (h n n.property).2.2
  choose f hf using hc
  have hi : Function.Injective f := by
    intro n m hnm
    obtain ⟨x,hx,he⟩ := hf n
    obtain ⟨y,hy,he'⟩ := hf m
    rw [hnm] at he
    have lower (i : ↥s) : (z:ℤ)^2 ≤ 2*(i.val:ℤ) := by exact_mod_cast (h i i.property).1
    have up (i : ↥s) : 2*(i.val:ℤ) < ((z:ℤ)+1)^2 := by exact_mod_cast (h i i.property).2.1
    have h1 := separated (Int.natCast_nonneg _) hx (lower n) (up m) (by linarith : 
      2*((m.val:ℤ)-n.val) = y^2-x^2)
    have h2 := separated (Int.natCast_nonneg _) hy (lower m) (up n) (by linarith :
      2*((n.val:ℤ)-m.val) = x^2-y^2)
    rw [le_antisymm h1 h2] at he'
    apply Subtype.ext
    omega
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

/-- The square-root approximation misses by at least D on an explicit scale.
Here z = 256D³. Its interval contains z+1 integers and at most 87D³ can
satisfy the small-surplus inequality. -/
theorem large_surplus (D : ℕ) (hd : 1 ≤ D) :
    ∃ n : ℕ, (256*D^3)^2 ≤ 2*n ∧ 2*n < (256*D^3+1)^2 ∧
      1 + √(2*(n:ℝ)+1) + D ≤ 4*(a n:ℝ)-n ∧ n ≤ (6*D)^6 := by
  let z := 256*D^3
  have h1 : 1 ≤ D^2 := by nlinarith
  have h2 : D ≤ D^3 := by nlinarith [Nat.mul_le_mul_left D h1]
  have hz : 27 ≤ z := by unfold z; omega
  have hD : D ≤ z := by unfold z; omega
  let s := Finset.Icc (z^2/2) (z^2/2+z)
  have card : s.card = z+1 := by unfold s; rw [Nat.card_Icc]; omega
  have hev : z^2 = 2*(z^2/2) := by
    have hsq : z^2 = 2 * (32768*D^6) := by unfold z; ring
    omega
  have hr : Nat.sqrt (3*z*D) ≤ 28*D^2 := by
    have h := Nat.sqrt_le (3*z*D)
    have h' : 3*z*D ≤ (28*D^2)^2 := by
      unfold z
      nlinarith [Nat.zero_le (D^4)]
    nlinarith
  have hc : (Nat.sqrt (3*z*D)+1) * (2*D+1) ≤ 87*D^3 := by
    calc
      _ ≤ (29*D^2) * (3*D) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hmem {n : ℕ} (hn : n ∈ s) : z^2 ≤ 2*n ∧ 2*n < (z+1)^2 := by
    obtain ⟨h,h'⟩ := mem_Icc.mp hn
    rw [show (z+1)^2 = z^2 + 2*z+1 by ring]
    omega
  have he : ∃ n ∈ s, n+1+z+D < 4*a n := by
    by_contra! h
    have := (count_near hz hD s fun n hn =>
      ⟨(hmem hn).1,(hmem hn).2,h n hn⟩).trans hc
    rw [card] at this
    unfold z at this
    omega
  obtain ⟨n,hn,h⟩ := he
  obtain ⟨hl,hu⟩ := hmem hn
  refine ⟨n,hl,hu,?_,?_⟩
  · have hs : 2*(n:ℝ)+1 ≤ ((z:ℝ)+1)^2 := by exact_mod_cast (show 2*n+1 ≤ (z+1)^2 by omega)
    have hsq := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (by positivity)] at hsq
    have hl' : (n:ℝ)+1+z+D+1 ≤ 4*(a n:ℝ) := by
      exact_mod_cast (show n+1+z+D+1 ≤ 4*a n by omega)
    linarith
  · have hb := Nat.pow_le_pow_left (show z+1 ≤ 257*D^3 by unfold z; omega) 2
    have : (257*D^3)^2 ≤ 2*(6*D)^6 := by nlinarith [Nat.zero_le (D^6)]
    omega

/-- Take the positive part only after forming the entire excess over capacity. -/
def offer (n u v : ℕ) : ℕ := u*v + (n+u+2*v-4*u*v)

lemma product_identity (u v : ℤ) :
    (2*u-1)*(4*v-1) = 2*(4*u*v-u-2*v)+1 := by ring

end LastEven
