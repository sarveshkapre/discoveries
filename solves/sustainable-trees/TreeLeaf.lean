import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Green functions after a leaf has been removed.
A and B are the shifted matrices on either side of a cut. The leaf
belongs to B. The restricted solution on B has been extended back over
that leaf with value x(v)/L. Here L denotes the original spectral radius.
No hypothesis about which vertex maximises the new diagonal is needed. -/
namespace TreeLeaf
open Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A R : Matrix ι ι ℝ} {B S : Matrix κ κ ℝ}
variable {x : ι → ℝ} {y : κ → ℝ} {u : ι} {v : κ} {L : ℝ}

lemma recover (i : ι) (inv : R * A = 1) {g : ι → ℝ} (eq : A *ᵥ x = g) :
    x i = R i ⬝ᵥ g := by
  rw [← eq]
  change x i = (R *ᵥ A *ᵥ x) i
  rw [mulVec_mulVec, inv, one_mulVec]

/-- Source in A. -/
theorem far_formula (w : ι) (a : R*A = 1) (b : S*B = 1)
    (h : 0 < R u u) (l : 0 < L) (prod : S v v = 1/R u u)
    (ax : A *ᵥ x = Pi.single w 1 + Pi.single u (y v))
    (by' : B *ᵥ y = Pi.single v (x u - y v/L)) :
    x w = R w w + L * R w u * R u w := by
  have p := recover u a ax
  have q := recover v b by'
  have t := recover w a ax
  simp only [dotProduct_add,dotProduct_single,mul_one,prod] at p q t
  rw [p] at q
  field_simp at q
  have hy : y v = L * R u w := by linarith
  rw [t,hy]
  ring

/-- Source in B. -/
theorem near_formula (w : κ) (a : R*A = 1) (b : S*B = 1)
    (h : 0 < R u u) (l : 0 < L) (prod : S v v = 1/R u u)
    (ax : A *ᵥ x = Pi.single u (y v))
    (by' : B *ᵥ y = Pi.single w 1 + Pi.single v (x u - y v/L)) :
    y w = S w w + (L*R u u-1) * R u u * S w v * S v w := by
  have p := recover u a ax
  have q := recover v b by'
  have t := recover w b by'
  simp only [dotProduct_add,dotProduct_single,mul_one,prod] at p q t
  rw [p] at q t
  field_simp at q
  have hy : y v = L * R u u * S v w := by linarith
  rw [t,hy]
  field_simp

theorem near_at_max {s h : ℝ} (hp : 0 < h) (eq : s = 1/h) :
    s + (L*h-1) * h * s * s = L := by
  rw [eq]
  field_simp
  ring

/-- The off-diagonal products can be bounded by Cauchy-Schwarz
for each of the two positive definite resolvents. -/
theorem far_bound {h d p q : ℝ} (l : 1 ≤ L) (hh : h ≤ 1/2) (hd : d ≤ h)
    (hp : p*q ≤ h^2) (pos : 0 < h) :
    d + L * p * q < L := by
  have h1 : p*q ≤ 1/4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ L by linarith)]

theorem near_bound {h s d p q : ℝ} (hp : 0 < h) (eq : s = 1/h) (hs : 1 ≤ L*h)
    (hd : d < s) (off : p*q ≤ s^2) :
    d + (L*h-1) * h * p * q < L := by
  have hs' : 0 ≤ (L*h-1)*h := mul_nonneg (by linarith) hp.le
  have ha := mul_le_mul_of_nonneg_left off hs'
  nlinarith [near_at_max (L:=L) hp eq]

#print axioms far_formula
#print axioms near_formula
#print axioms near_at_max
#print axioms far_bound
#print axioms near_bound
end TreeLeaf
