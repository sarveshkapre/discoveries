import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A violating cut for the positive increment. The input is the cut
inequality after multiplying by k. Lists ix, ox, il, ol are the high
and low entering and leaving residues. The last two lists are the
entering and leaving residues on edges off the cycle. -/
namespace DirectLift

def ceilRatio (x y : ℤ) : ℤ := - ((-x) / y)
def count (k c t s : ℤ) : ℤ :=
  max (ceilRatio (k+s) (c-2)) (ceilRatio (k+t) c)

lemma ceilRatio_le (x y n : ℤ) (hy : 0 < y) :
    ceilRatio x y ≤ n ↔ x ≤ y * n := by
  unfold ceilRatio
  rw [neg_le, Int.le_ediv_iff_mul_le hy, neg_mul, neg_le_neg_iff, mul_comm]

lemma count_le (k c t s n : ℤ) (hc : 3 ≤ c) :
    count k c t s ≤ n ↔ k + s ≤ (c-2)*n ∧ k + t ≤ c*n := by
  rw [count, max_le_iff, ceilRatio_le _ _ _ (by omega), ceilRatio_le _ _ _ (by omega)]

private lemma total (l : List ℤ) (f : ℤ → ℤ) (b : ℤ)
    (h : ∀ z ∈ l, f z ≤ b) :
    (l.map f).sum ≤ b * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hb := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega

def fee (k : ℤ) (ix ox il ol ii oo : List ℤ) : ℤ :=
  (ix.map (fun r => k-r)).sum + (ox.map (fun r => r-k)).sum +
  (il.map (fun r => -r)).sum + (ol.map (fun r => r-k)).sum +
  (ii.map (fun r => -r)).sum + (oo.map (fun r => r-k)).sum

theorem cut_bound (k c t s : ℤ) (hc : 3 ≤ c) (ix ox il ol ii oo : List ℤ)
    (hx : ∀ r ∈ ix, k-c < r) (hy : ∀ r ∈ ox, r < k)
    (hz : ∀ r ∈ il, 0 < r) (hw : ∀ r ∈ ol, r < k-c)
    (hi : ∀ r ∈ ii, 0 < r) (ho : ∀ r ∈ oo, r < k)
    (balanced : ix.length + il.length = ox.length + ol.length)
    (full : t ≤ (ix.length:ℤ) + ox.length + il.length + ol.length + ii.length + oo.length)
    (rest : s ≤ (ii.length:ℤ) + oo.length)
    (violation : k ≤ fee k ix ox il ol ii oo) :
    2 * count k c t s ≤ (ix.length:ℤ) + ox.length := by
  have x := total ix (fun r => k-r) (c-1) (fun r h => by have := hx r h; omega)
  have y := total ox (fun r => r-k) (-1) (fun r h => by have := hy r h; omega)
  have z := total il (fun r => -r) (-1) (fun r h => by have := hz r h; omega)
  have w := total ol (fun r => r-k) (-(c+1)) (fun r h => by have := hw r h; omega)
  have i := total ii (fun r => -r) (-1) (fun r h => by have := hi r h; omega)
  have o := total oo (fun r => r-k) (-1) (fun r h => by have := ho r h; omega)
  let d : ℤ := (ix.length:ℤ) - ol.length
  have hd : 2 * d ≤ (ix.length:ℤ) + ox.length := by unfold d; omega
  have hf : k + ((ix.length:ℤ) + ox.length + il.length + ol.length + ii.length + oo.length) ≤
      c * d := by
    unfold d
    unfold fee at violation
    linarith only [violation,x,y,z,w,i,o]
  have hr : count k c t s ≤ d := by
    rw [count_le _ _ _ _ _ hc]
    constructor
    · rw [sub_mul]; omega
    · omega
  omega

#print axioms cut_bound
end DirectLift
