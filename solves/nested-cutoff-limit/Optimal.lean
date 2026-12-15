import Approach

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

variable {r c u v k M : ℝ}

lemma ratios (o : Opt r c) :
    ∃ t k m : ℝ, 1/2 ≤ t ∧ t ≤ 1 ∧ 4/5 ≤ k ∧ 0 < m ∧ m < t ∧
      m*k = 2*t-k ∧ low c 1 k = base 1 k t + c*(2*t-k)^4 := by
  let t := (1+r)/(1+3*r)
  let k := t*(1+r)
  let m := (1-r)/(1+r)
  have a := o.r0
  have b := o.r1
  have rp : 0 < r := by linarith
  have tp : 0 < t := by unfold t; positivity
  have kp : 0 < k := by unfold k; positivity
  have tl : 1/2 ≤ t := by unfold t; rw [le_div_iff₀ (by positivity)]; linarith
  have th : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have kl : 4/5 ≤ k := by
    unfold k t
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (r-1/5)]
  have mp : 0 < m := div_pos (by linarith) (by positivity)
  have mt : m < t := by
    apply lt_of_lt_of_le _ tl
    unfold m; rw [div_lt_iff₀ (by positivity)]; linarith
  have mk : m*k = 2*t-k := by
    unfold m k
    field_simp
    ring
  refine ⟨t,k,m,tl,th,kl,mp,mt,mk,?_⟩
  have e : k*(1-t)-2*t*(k-t) = 0 := by unfold k t; field_simp; ring
  have d : k-t-r*t = 0 := by unfold k; ring
  have g := core_id c 1 k t
  rw [H_id o,e,d] at g
  apply mul_left_cancel₀ (show k^2 ≠ 0 by positivity)
  linarith only [g]

lemma grow {m t : ℝ} (hm : 0 < m) (ht : m ≤ t) (hn : t ≤ 1)
    (mk : m*k = 2*t-k) (e : low c 1 k = base 1 k t + c*(2*t-k)^4)
    (g : Fit 1 k v) :
    Fit 1 k (low c 1 k + m^4*(v-low c 1 k)) := by
  have A := g.scale hm
  rw [mul_one,mk] at A
  have B := Fit.add ht hn A
  convert B using 1
  have l : low c 1 k + m^4*(v-low c 1 k) =
      base 1 k t+c*(2*t-k)^4 + m^4*(v-(2*k+c*k^4)) := by
    unfold low at *
    linarith only [e]
  rw [l,←mk]
  ring

lemma pass {t b : ℝ} (p : Top c u) (hb : 0 < b) (ht : b ≤ t) (hn : t ≤ 1)
    (bk : b*k = 2*t-1) (tt : 2*t-1 = u)
    (g : Fit 1 k v) :
    Fit 1 1 (3*rate c u + b^4*(v-low c 1 k)) := by
  have A := g.scale hb
  rw [mul_one,bk] at A
  have B := Fit.add ht hn A
  have e := top_id p 1 t
  rw [one_pow,tt,mul_one,mul_one u,sub_self] at e
  have l : 3*rate c u = base 1 1 t + c*(2*t-1)^4 := by
    rw [tt]
    linarith only [e]
  rw [l,←bk]
  convert B using 1
  rw [←bk]
  unfold low
  ring

lemma lower (o : Opt r c) (p : Top c u)
    (h : ∀ y, Fit 1 1 y → y ≤ M) : 3*rate c u ≤ M := by
  obtain ⟨t,k,m,_,th,kl,mp,mt,mk,e⟩ := ratios o
  let b := u/k
  have kp : 0 < k := by linarith
  have bp : 0 < b := div_pos (by linarith [p.u0]) kp
  have bt : b ≤ (1+u)/2 := by
    unfold b; rw [div_le_iff₀ kp]
    nlinarith [p.u0,p.u1]
  let S : Set ℝ := {v | Fit 1 k v}
  have B : ∀ v ∈ S, v ≤ low c 1 k + (M-3*rate c u)/b^4 := by
    intro v hv
    have l := h _ (pass p bp bt (by linarith [p.u1]) (k:=k)
      (by unfold b; rw [div_mul_cancel₀ _ kp.ne']; ring) (by ring) hv)
    have r : v-low c 1 k ≤ (M-3*rate c u)/b^4 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [l]
    linarith only [r]
  have non : S.Nonempty := ⟨0,Fit.start k⟩
  have high := csSup_le non B
  have aux : sSup S ≤ low c 1 k + (sSup S-low c 1 k)/m^4 := by
    apply csSup_le non
    intro v hv
    have l := le_csSup (show BddAbove S from ⟨_,B⟩)
      (show _ ∈ S from grow mp mt.le th mk e hv)
    rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [l]
  have q : 0 < 1-m^4 := sub_pos.mpr (pow_lt_one₀ mp.le (mt.trans_le th) (by decide))
  have lb : low c 1 k ≤ sSup S := by
    apply le_of_mul_le_mul_right _ q
    rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)] at aux
    linarith only [aux]
  have g : 0 ≤ (M-3*rate c u)/b^4 := by linarith
  rw [le_div_iff₀ (by positivity)] at g
  linarith

end
end NestedCut.Unequal.Sharp
