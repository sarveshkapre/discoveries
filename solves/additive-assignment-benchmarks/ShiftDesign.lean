import Mathlib

/-! A short character obstruction to equality in a binary difference design.
The hypotheses specify the multiplicities and nonprincipal character identities.
Translate the shifts off zero before applying the last theorem. -/
namespace Assignment
namespace ShiftDesign
open Finset
variable {G I : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def Pairs (S : Finset G) : Prop :=
  ∀ g : G, ((S ×ˢ S).filter (fun x => x.1+x.2 = g)).card =
    if g = 0 then S.card else 2

theorem moment (S : Finset G) (hp : Pairs S) (w : G → ℤ)
    (hm : ∀ x y, w (x+y) = w x * w y) (hz : w 0 = 1) (hs : ∑ x, w x = 0) :
    (∑ x ∈ S, w x)^2 = (S.card : ℤ)-2 := by
  let P := S ×ˢ S
  let sumPair : G × G → G := fun v => v.1 + v.2
  calc
    _ = ∑ v ∈ P, w (sumPair v) := by
      rw [sq, sum_mul_sum]
      simp only [P,sum_product,sumPair,hm]
    _ = ∑ g : G, ∑ v ∈ P with sumPair v = g, w (sumPair v) :=
      (sum_fiberwise P sumPair (fun v => w (sumPair v))).symm
    _ = ∑ g : G, (2 * w g + if g = 0 then (S.card : ℤ)-2 else 0) := by
      apply sum_congr rfl
      intro g _
      rw [sum_congr rfl (g := fun _ => w g) (fun v hv => congrArg w (mem_filter.mp hv).2),
        sum_const,nsmul_eq_mul]
      have hf : (P.filter (fun v => sumPair v = g)).card = if g = 0 then S.card else 2 := hp g
      rw [hf]
      by_cases he : g = 0
      · subst g
        simp [hz]
      · simp [he]
    _ = _ := by rw [sum_add_distrib,← mul_sum,hs]; simp

lemma square_bound [Fintype I] (j : I) (a : I → ℤ) (k : ℕ)
    (hm : ∀ i, (a i)^2 = (k:ℤ)-2) (hs : ∑ i, a i = -(k:ℤ)) :
    k = 2 ∨ k = 3 ∨ k = 6 := by
  have d : a j ∣ ∑ i, a i := by
    apply dvd_sum
    intro i _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hm i).trans (hm j).symm) with h|h
    · rw [h]
    · rw [h]; simp
  rw [hs,dvd_neg] at d
  have e : a j ∣ (2:ℤ) := by
    have h := dvd_sub d (dvd_pow_self (a j) (by decide : 2 ≠ 0))
    rwa [show (k:ℤ)-(a j)^2 = 2 by linarith [hm j]] at h
  have lo := Int.le_of_dvd (by decide : (0:ℤ) < 2) (neg_dvd.mpr e)
  have hi := Int.le_of_dvd (by decide : (0:ℤ) < 2) e
  generalize hx : a j = t at lo hi
  have h := hm j
  rw [hx] at h
  have low : -2 ≤ t := by omega
  interval_cases t <;> norm_num at h <;> omega

theorem shift_sizes [Fintype I] (j : I) (S : Finset G) (hp : Pairs S)
    (W : I → G → ℤ) (hm : ∀ i x y, W i (x+y) = W i x * W i y)
    (hz : ∀ i, W i 0 = 1) (hs : ∀ i, ∑ x, W i x = 0)
    (hc : ∀ x ∈ S, ∑ i, W i x = -1) :
    S.card = 2 ∨ S.card = 3 ∨ S.card = 6 := by
  apply square_bound j (fun i => ∑ x ∈ S, W i x)
  · intro i
    exact moment S hp (W i) (hm i) (hz i) (hs i)
  · rw [sum_comm, sum_congr rfl (g := fun _ => (-1:ℤ)) hc]
    simp

end ShiftDesign
end Assignment
#print axioms Assignment.ShiftDesign.moment
#print axioms Assignment.ShiftDesign.square_bound
#print axioms Assignment.ShiftDesign.shift_sizes
