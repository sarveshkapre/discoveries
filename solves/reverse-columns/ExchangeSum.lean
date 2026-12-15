import Convolution
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

def bulk (s : Bag) : ℝ := (s.map mass).prod
lemma front (a : ℕ) (r : Bag) : bulk (a ::ₘ r) = mass a * bulk r := by simp [bulk]
lemma bulk_pos (hx : High 1 x) : 0 < bulk x := by
  induction x using Multiset.induction_on with
  | empty => simp [bulk]
  | cons a s ih =>
    rw [front]
    exact mul_pos (pos (high_cons.mp hx).1) (ih (high_cons.mp hx).2)

def fare (w : ℕ) (x t : Bag) := bulk (w ::ₘ x) / bulk t * |(Krow w t x : ℝ)|

def pattern (w a b : ℕ) (x t : Bag) : Prop :=
  ∃ (c d i j : ℕ) (r : Bag), b*c = i ∧ a*d = i ∧ c*j = w*a ∧ d*j = w*b ∧
    i < w ∧ i ∉ x ∧ x = supply a b c d j r ∧ t = output w a b i r

lemma fare_le (hw : 1 < w) (ha : 1 < a) (ab : a < b)
    (bc : b*c = i) (ad : a*d = i) (cj : c*j = w*a) (dj : d*j = w*b)
    (hx : High 1 x) (lt : Below w x) (sm : i < w) (nx : i ∉ x)
    (h : x = supply a b c d j r) :
    fare w x (output w a b i r) ≤ mass c * mass j / mass (w*a) := by
  have k := exchange hw ha ab bc ad cj dj hx lt sm nx h
  have hs : 1 < d ∧ 1 < j ∧ High 1 r := by simp only [h,supply,high_cons] at hx;exact hx.2.2.2
  have hb : 1 < b := ha.trans ab
  have mi := pos (show 1 < i by rw [←ad];exact ha.trans (grow ha hs.1))
  have ma := pos (hw.trans (grow hw ha))
  have mb := pos (hw.trans (grow hw hb))
  have mr := bulk_pos hs.2.2
  have mc := nonneg c
  have mj := nonneg j
  have h1 := branch hw hb
  have h2 := branch ha hs.1
  rw [ad] at h2
  rw [fare,k,h]
  simp only [Int.cast_neg,Int.cast_one,abs_neg,abs_one,mul_one,output,supply,front]
  field_simp
  have t := mul_le_mul h1 h2 (mul_nonneg (nonneg _) (nonneg _)) mb.le
  nlinarith [mul_le_mul_of_nonneg_right t (mul_nonneg mc mj)]

theorem fixed (hw : 1 < w) (ha : 1 < a) (ab : a < b) (hx : High 1 x)
    (lt : Below w x) (T : Finset Bag) (h : ∀ t ∈ T, pattern w a b x t) :
    ∑ t ∈ T, fare w x t ≤ 1 := by
  unfold pattern at h
  choose! C D I J R hC using h
  let f (t : Bag) := (C t,J t)
  have ss : T.image f ⊆ splits (w*a) := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_,_,e,_,_,_,hs,_⟩ := hC t ht
    refine criteria.mpr ⟨hx _ ?_,hx _ ?_,e⟩ <;> simp [f,hs,supply]
  have inj : Set.InjOn f (↑T) := by
    intro t ht u hu e
    obtain ⟨ct,_,_,dt,_,_,st,pt⟩ := hC t ht
    obtain ⟨cu,_,_,du,_,_,su,pu⟩ := hC u hu
    obtain ⟨ec,ej⟩ := Prod.mk.inj e
    have jr : 1 < J u := hx _ (by simp [su,supply])
    rw [ej] at dt
    have ed := Nat.eq_of_mul_eq_mul_right (show 0 < J u by omega) (dt.trans du.symm)
    rw [ec,ed,ej] at st
    rw [ec] at ct
    have er := st.symm.trans su
    simp [supply] at er
    rw [er,←ct,cu] at pt
    exact pt.trans pu.symm
  let g (p : ℕ × ℕ) := mass p.1 * mass p.2 / mass (w*a)
  have mp := pos (hw.trans (grow hw ha))
  calc
    _ ≤ ∑ t ∈ T, g (f t) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨bc,ad,cj,dj,sm,nx,hx',pt⟩ := hC t ht
      conv_lhs => rw [pt]
      exact fare_le hw ha ab bc ad cj dj hx lt sm nx hx'
    _ = ∑ p ∈ T.image f, g p := (Finset.sum_image inj).symm
    _ ≤ ∑ p ∈ splits (w*a), g p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg ss
      exact fun p _ _ => div_nonneg (mul_nonneg (nonneg _) (nonneg _)) mp.le
    _ ≤ 1 := by
      unfold g;rw [←Finset.sum_div]
      exact div_le_one_of_le₀ (branches _) mp.le

#print axioms fixed
end Tree

end
end FactorPoset.Filter
