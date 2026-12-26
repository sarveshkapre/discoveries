module

public import Mathlib.Tactic

@[expose] public section

namespace A369819

def mass (a b c d : ℤ) : ℤ :=
  max a 0 + max b 0 + max c 0 + max d 0

def slopeQ (d0 : ℤ) : ℤ := 6 - 20*d0
def slopeV (d0 d1 : ℤ) : ℤ := 7 - 5*d0 - 15*d1
def slopeU (d0 d1 d2 : ℤ) : ℤ := 23 - 5*d0 - 15*d1 - 30*d2
def slopeJ (odd : Bool) (d0 d1 d3 : ℤ) : ℤ :=
  if odd then 7 - 25*d0 + 15*d1 - 30*d3 else 1 - 5*d0 - 15*d1 - 30*d3

def exceptional (odd : Bool) (d0 d1 d2 d3 : ℤ) : Prop :=
  (d0 = 0 ∧ d1 = 2 ∧ d2 = 0 ∧ d3 = (if odd then 1 else -1)) ∨
    if odd then (d0 = 0 ∧ d1 = 0 ∧ d2 = 1 ∧ d3 = 1) ∨
      (d0 = 1 ∧ d1 = 1 ∧ d2 = 0 ∧ d3 = 0)
    else d0 = 1 ∧ d1 = 0 ∧ d2 = 1 ∧ d3 = 0

instance (odd : Bool) (d0 d1 d2 d3 : ℤ) : Decidable (exceptional odd d0 d1 d2 d3) := by
  unfold exceptional
  split <;> infer_instance

def slopeCertificate (odd : Bool) (d0 d1 d2 d3 : ℤ) : Prop :=
  let a := slopeQ d0
  let b := slopeV d0 d1
  let c := slopeU d0 d1 d2
  let d := slopeJ odd d0 d1 d3
  14 ≤ mass a b c d ∨ 31 ≤ mass (-a) (-b) (-c) (-d) ∨ exceptional odd d0 d1 d2 d3

instance (odd : Bool) (d0 d1 d2 d3 : ℤ) : Decidable (slopeCertificate odd d0 d1 d2 d3) := by
  unfold slopeCertificate
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem verifySlopes (odd : Bool) (a : Fin 4) (b : Fin 7) (c : Fin 11) (d : Fin 15) :
    slopeCertificate odd ((a.val : ℤ)-1) ((b.val : ℤ)-3)
      ((c.val : ℤ)-5) ((d.val : ℤ)-7) := by
  have h : ∀ (parity : Bool) (i : Fin 4) (j : Fin 7) (k : Fin 11) (l : Fin 15),
      slopeCertificate parity ((i.val : ℤ)-1) ((j.val : ℤ)-3)
        ((k.val : ℤ)-5) ((l.val : ℤ)-7) := by decide
  exact h odd a b c d

theorem slope_cases (odd : Bool) {d0 d1 d2 d3 : ℤ}
    (ha : -1 ≤ d0 ∧ d0 ≤ 2) (hb : -3 ≤ d1 ∧ d1 ≤ 3)
    (hc : -5 ≤ d2 ∧ d2 ≤ 5) (hd : -7 ≤ d3 ∧ d3 ≤ 7) :
    slopeCertificate odd d0 d1 d2 d3 := by
  let a : Fin 4 := ⟨(d0+1).toNat, by omega⟩
  let b : Fin 7 := ⟨(d1+3).toNat, by omega⟩
  let c : Fin 11 := ⟨(d2+5).toNat, by omega⟩
  let d : Fin 15 := ⟨(d3+7).toNat, by omega⟩
  have h0 : (a.val : ℤ)-1 = d0 := by dsimp [a]; omega
  have h1 : (b.val : ℤ)-3 = d1 := by dsimp [b]; omega
  have h2 : (c.val : ℤ)-5 = d2 := by dsimp [c]; omega
  have h3 : (d.val : ℤ)-7 = d3 := by dsimp [d]; omega
  simpa only [h0,h1,h2,h3] using verifySlopes odd a b c d

private theorem max_scaled {h x a : ℤ} (he : h*a ≤ 30*x+5000) :
    h*max a 0 ≤ 30*max x 0+5000 := by
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha]
    have hx := le_max_left x 0
    omega
  · rw [max_eq_right ha.le, mul_zero]
    have hx := le_max_right x 0
    omega

/-- With bounded lower-order digit errors, only the exceptional slopes can
    give a collision above the proposed leading coefficient. -/
theorem exclude_nonexceptional (odd : Bool) {h p d0 d1 d2 d3 q v u j : ℤ}
    (hh : 20000 ≤ h) (hp : 16*h+29970 ≤ 30*p)
    (hd0 : -1 ≤ d0 ∧ d0 ≤ 2) (hd1 : -3 ≤ d1 ∧ d1 ≤ 3)
    (hd2 : -5 ≤ d2 ∧ d2 ≤ 5) (hd3 : -7 ≤ d3 ∧ d3 ≤ 7)
    (eq : |30*q-h*slopeQ d0| ≤ 5000) (ev : |30*v-h*slopeV d0 d1| ≤ 5000)
    (eu : |30*u-h*slopeU d0 d1 d2| ≤ 5000)
    (ej : |30*j-h*slopeJ odd d0 d1 d3| ≤ 5000)
    (hpos : p+d0+mass q v u j ≤ h) (hneg : mass (-q) (-v) (-u) (-j) < h) :
    exceptional odd d0 d1 d2 d3 := by
  have hl := slope_cases odd hd0 hd1 hd2 hd3
  unfold slopeCertificate at hl
  dsimp at hl
  have h0 : 0 ≤ h := by omega
  obtain ⟨eq₁, eq₂⟩ := abs_le.mp eq
  obtain ⟨ev₁, ev₂⟩ := abs_le.mp ev
  obtain ⟨eu₁, eu₂⟩ := abs_le.mp eu
  obtain ⟨ej₁, ej₂⟩ := abs_le.mp ej
  rcases hl with hl | hl | hl
  · have hw := mul_le_mul_of_nonneg_left hl h0
    have ha := max_scaled (show h*slopeQ d0 ≤ 30*q+5000 by omega)
    have hb := max_scaled (show h*slopeV d0 d1 ≤ 30*v+5000 by omega)
    have hc := max_scaled (show h*slopeU d0 d1 d2 ≤ 30*u+5000 by omega)
    have hd := max_scaled (show h*slopeJ odd d0 d1 d3 ≤ 30*j+5000 by omega)
    unfold mass at hw hpos
    simp only [mul_add] at hw
    linarith
  · have hw := mul_le_mul_of_nonneg_left hl h0
    have ha := max_scaled (show h*(-slopeQ d0) ≤ 30*(-q)+5000 by
      rw [mul_neg]; omega)
    have hb := max_scaled (show h*(-slopeV d0 d1) ≤ 30*(-v)+5000 by
      rw [mul_neg]; omega)
    have hc := max_scaled (show h*(-slopeU d0 d1 d2) ≤ 30*(-u)+5000 by
      rw [mul_neg]; omega)
    have hd := max_scaled (show h*(-slopeJ odd d0 d1 d3) ≤ 30*(-j)+5000 by
      rw [mul_neg]; omega)
    unfold mass at hw hneg
    simp only [mul_add] at hw
    linarith
  · exact hl

end A369819

#print axioms A369819.slope_cases
#print axioms A369819.exclude_nonexceptional
