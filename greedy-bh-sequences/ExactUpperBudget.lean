module

public import DigitData

@[expose] public section

namespace A369819

def Affine.keep (x : Affine) : Affine :=
  if 0 < x.slope ∨ (x.slope=0 ∧ 0 < x.offset) then x else point 0

private theorem keep_bound (x : Affine) (n : ℤ) : x.keep.eval n ≤ max (x.eval n) 0 := by
  unfold Affine.keep
  split
  · exact le_max_left .. 
  · simpa using (le_max_right (x.eval n) 0)

def Five.mass (x : Five ℤ) : ℤ := max x.top 0 + A369819.mass x.fourth x.third x.second x.units

def Five.selected (x : Five Affine) : Affine :=
  x.top.keep+x.fourth.keep+x.third.keep+x.second.keep+x.units.keep

private theorem selected_bound (x : Five Affine) (n : ℤ) :
    x.selected.eval n ≤ (x.map (·.eval n)).mass := by
  simp only [Five.selected, Five.mass, Five.map, mass, eval_add]
  have ht := keep_bound x.top n
  have hf := keep_bound x.fourth n
  have hg := keep_bound x.third n
  have hs := keep_bound x.second n
  have hu := keep_bound x.units n
  omega

def Affine.leFromOne (a b : Affine) : Prop := a.slope ≤ b.slope ∧ a.eval 1 ≤ b.eval 1

instance (a b : Affine) : Decidable (a.leFromOne b) := by unfold Affine.leFromOne; infer_instance

theorem Affine.leFromOne_sound {a b : Affine} {n : ℤ}
    (hn : 1 ≤ n) (hb : a.leFromOne b) : a.eval n ≤ b.eval n := by
  have hh := mul_nonneg (sub_nonneg.mpr hb.1) (show 0 ≤ n-1 by omega)
  have h0 := hb.2
  simp only [Affine.eval, mul_one] at h0
  unfold Affine.eval
  nlinarith only [hh,h0]

def shiftedRows (r : ℕ) (d0 d1 d2 d3 : ℤ) : Five Affine :=
  let f := exactRow r
  let t := prefixRow r
  ⟨f.top+point d0,
    f.fourth-scale d0 t.Q+point d1,
    f.third-scale d0 t.V-scale d1 t.m+point d2,
    f.second-scale d0 t.U-scale d1 t.m-scale d2 t.h+point d3,
    f.units-scale d0 t.J-scale d1 t.e-point d2-scale d3 t.a⟩

def Rejects (r : ℕ) (d0 d1 d2 d3 : ℤ) : Prop :=
  let b := shiftedRows r d0 d1 d2 d3
  let h := (prefixRow r).h
  (h+point 1).leFromOne b.selected ∨ h.leFromOne (b.map Neg.neg).selected

instance (r : ℕ) (d0 d1 d2 d3 : ℤ) : Decidable (Rejects r d0 d1 d2 d3) := by
  unfold Rejects
  infer_instance

def ValidUpperRow (r : ℕ) : Prop :=
  ∀ (i : Fin 4) (j : Fin 7) (k : Fin 11) (l : Fin 15),
    Rejects r ((i.val : ℤ)-1) ((j.val : ℤ)-3) ((k.val : ℤ)-5) ((l.val : ℤ)-7)

instance (r : ℕ) : Decidable (ValidUpperRow r) := by unfold ValidUpperRow; infer_instance

private theorem rejection_sound {r : ℕ} {n d0 d1 d2 d3 : ℤ}
    (hn : 1 ≤ n) (hr : Rejects r d0 d1 d2 d3) :
    let h := (prefixAt r n).h
    let v := (shiftedRows r d0 d1 d2 d3).map (·.eval n)
    (h < v.mass) ∨ (h ≤ (v.map Neg.neg).mass) := by
  dsimp only [prefixAt,Prefix.map]
  unfold Rejects at hr
  dsimp only at hr
  rcases hr with hr | hr
  · left
    have h₁ := Affine.leFromOne_sound hn hr
    have h₂ := selected_bound (shiftedRows r d0 d1 d2 d3) n
    simp only [eval_add,eval_point] at h₁
    omega
  · right
    have h₁ := Affine.leFromOne_sound hn hr
    have h₂ := selected_bound ((shiftedRows r d0 d1 d2 d3).map Neg.neg) n
    have hs : (((shiftedRows r d0 d1 d2 d3).map Neg.neg).map (·.eval n)) =
        (((shiftedRows r d0 d1 d2 d3).map (·.eval n)).map Neg.neg) := by
      unfold Five.map
      simp only [eval_neg]
    rw [hs] at h₂
    exact h₁.trans h₂

theorem exact_carry_rejected {r : ℕ} {n d0 d1 d2 d3 : ℤ}
    (hn : 1 ≤ n) (hv : ValidUpperRow r)
    (h0 : -1 ≤ d0 ∧ d0 ≤ 2) (h1 : -3 ≤ d1 ∧ d1 ≤ 3)
    (h2 : -5 ≤ d2 ∧ d2 ≤ 5) (h3 : -7 ≤ d3 ∧ d3 ≤ 7) :
    let h := (prefixAt r n).h
    let x := (shiftedRows r d0 d1 d2 d3).map (·.eval n)
    h < x.mass ∨ h ≤ (x.map Neg.neg).mass := by
  let a : Fin 4 := ⟨(d0+1).toNat, by omega⟩
  let b : Fin 7 := ⟨(d1+3).toNat, by omega⟩
  let c : Fin 11 := ⟨(d2+5).toNat, by omega⟩
  let d : Fin 15 := ⟨(d3+7).toNat, by omega⟩
  have ha : (a.val : ℤ)-1 = d0 := by dsimp [a]; omega
  have hb : (b.val : ℤ)-3 = d1 := by dsimp [b]; omega
  have hc : (c.val : ℤ)-5 = d2 := by dsimp [c]; omega
  have hd : (d.val : ℤ)-7 = d3 := by dsimp [d]; omega
  apply rejection_sound hn
  simpa only [ha,hb,hc,hd] using hv a b c d

end A369819

#print axioms A369819.exact_carry_rejected
