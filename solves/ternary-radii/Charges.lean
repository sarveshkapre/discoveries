import Warm
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


lemma half_step (k : ℕ) :
    ((((k+1:ℕ):ℚ))⁻¹)^2 ≤ ((k:ℚ)+1/2)⁻¹ - ((↑(k+1:ℕ):ℚ)+1/2)⁻¹ := by
  push_cast
  field_simp
  linarith

lemma half_sum (a n : ℕ) :
    (∑ j : Fin n, (((a+j.val+1:ℕ):ℚ)⁻¹)^2) ≤
      ((a:ℚ)+1/2)⁻¹ - ((↑(a+n:ℕ):ℚ)+1/2)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,← Nat.add_assoc]
    linarith [half_step (a+n)]

structure Plan where
  r : ℕ
  s : ℕ
  B : ℕ
  a : ℕ
  c : ℕ
  L : ℚ
  rs : r ≤ s
  sb : s ≤ B
  maxB : B ≤ 400
  near : a ≤ s
  mid : c < B
  far : 3*c < 800

variable (P : Plan)

abbrev Index := Fin (P.B-P.s) ⊕ Fin (400-P.B) ⊕ Fin 2979

def row : Index P → ℕ :=
  Sum.elim (fun j => P.s+1+j.val) (Sum.elim (fun j => P.B+1+j.val) (fun j => 401+j.val))

def price : Index P → ℚ :=
  Sum.elim (fun j => ((P.s-P.a+j.val+1:ℕ):ℚ))
    (Sum.elim (fun j => ((P.B-P.c+j.val+1:ℕ):ℚ))
      (fun j => ((800-3*P.c+j.val+1:ℕ):ℚ)/3))

lemma price_pos (x : Index P) : 0 < price P x := by
  rcases x with j|j|j <;> simp only [price,Sum.elim_inl,Sum.elim_inr] <;> positivity

def freePrice (m : ℕ) (x : Index P) : ℚ :=
  if row P x < P.s+1+m then 0 else (price P x)⁻¹

def charge (m : ℕ) : ℚ :=
  (((P.s-P.a+m:ℕ):ℚ)+1/2)⁻¹ - (((P.B-P.a:ℕ):ℚ)+1/2)⁻¹ +
  (((P.B-P.c:ℕ):ℚ)⁻¹ - ((400-P.c:ℕ):ℚ)⁻¹ +
  9*(((800-3*P.c:ℕ):ℚ)⁻¹-((3779-3*P.c:ℕ):ℚ)⁻¹))

lemma front_cost (m : ℕ) (hm : m ≤ P.B-P.s) :
    (∑ j : Fin (P.B-P.s), (freePrice P m (.inl j))^2) ≤
    (((P.s-P.a+m:ℕ):ℚ)+1/2)⁻¹ - (((P.B-P.a:ℕ):ℚ)+1/2)⁻¹ := by
  let f (x : ℕ) : ℚ := if x < m then 0 else (((P.s-P.a+x+1:ℕ):ℚ)⁻¹)^2
  have e (j : Fin (P.B-P.s)) : (freePrice P m (.inl j))^2 = f j.val := by
    simp only [freePrice,row,price,Sum.elim_inl,Nat.add_lt_add_iff_left,f]
    split <;> simp
  simp only [e,Fin.sum_univ_eq_sum_range]
  rw [show P.B-P.s=m+(P.B-P.s-m) by omega,sum_range_add]
  have hz : ∑ j ∈ range m, f j = 0 :=
    sum_eq_zero fun j hj => if_pos (mem_range.mp hj)
  rw [hz,zero_add,←Fin.sum_univ_eq_sum_range]
  have hi := half_sum (P.s-P.a+m) (P.B-P.s-m)
  have hf (j : Fin (P.B-P.s-m)) :
      f (m+j.val) = (((P.s-P.a+m+j.val+1:ℕ):ℚ)⁻¹)^2 := by
    unfold f
    rw [if_neg (by omega),Nat.add_assoc (P.s-P.a) m]
  simp only [hf]
  have := P.near
  have := P.sb
  rwa [show P.s-P.a+m+(P.B-P.s-m)=P.B-P.a by omega] at hi

lemma total_cost (m : ℕ) (hm : m ≤ P.B-P.s) :
    (∑ x, (freePrice P m x)^2) ≤ charge P m := by
  have := P.near
  have := P.sb
  have := P.maxB
  have := P.mid
  have := P.far
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,charge]
  apply add_le_add (front_cost P m hm)
  apply add_le_add
  · have e (j : Fin (400-P.B)) :
        (freePrice P m (.inr (.inl j)))^2 = (((P.B-P.c+j.val+1:ℕ):ℚ)⁻¹)^2 := by
      unfold freePrice
      rw [if_neg (by simp only [row,Sum.elim_inr,Sum.elim_inl]; omega)]
      rfl
    simp only [e]
    have h := series_bound (P.B-P.c) (400-P.B) (by omega)
    rwa [show P.B-P.c+(400-P.B)=400-P.c by omega] at h
  · have e (j : Fin 2979) :
        (freePrice P m (.inr (.inr j)))^2 = 9 * (((800-3*P.c+j.val+1:ℕ):ℚ)⁻¹)^2 := by
      unfold freePrice
      rw [if_neg (by simp only [row,Sum.elim_inr]; omega)]
      simp only [price,Sum.elim_inr,div_eq_mul_inv]
      ring
    simp only [e, ← mul_sum]
    have h := series_bound (800-3*P.c) 2979 (by omega)
    rw [show 800-3*P.c+2979=3779-3*P.c by omega] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)

end
end Ternary.Quad.Radii
