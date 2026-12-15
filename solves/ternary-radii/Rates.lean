import Walk

/-! Charge the squared deviations of all three colors to a single row.
The rows held exactly have zero cost in the trace estimate. -/
namespace Ternary.Quad
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {p v : Point J}

lemma stat_on_live (hr : Refines v p) (hm : ∀ j, ∑ c, v j c = 0)
    (z : J → Color) : stat (projected p z) v = stat (test z) v := by
  apply sum_congr rfl
  intro j _
  let m := if z j ∈ supp p j then 1 / ((supp p j).card : ℚ) else 0
  have h (c : Color) : projected p z j c * v j c = (test z j c - m) * v j c := by
    by_cases g : c ∈ supp p j
    · simp [projected,coef,g,delta,test,m,eq_comm]
    · have e : p j c = 0 := by simpa [supp] using g
      rw [hr j c e,mul_zero,mul_zero]
  simp [h,sub_mul,sum_sub_distrib,← mul_sum,hm]

lemma zero_test (u : Rows J) (hm : ∀ j, ∑ c, v j c = 0) (i : ℕ)
    (ha : ∀ c : Fin 2, stat (test (query u i c.castSucc)) v = 0)
    (c : Color) : stat (test (query u i c)) v = 0 := by
  have h : ∑ c, stat (test (query u i c)) v = 0 := by
    simp only [stat_test,query]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [←hm j]
    exact Fintype.sum_equiv (Equiv.subLeft (u i j)) _ _ (fun _ => rfl)
  have h0 : stat (test (query u i 0)) v = 0 := ha 0
  have h1 : stat (test (query u i 1)) v = 0 := ha 1
  rw [Fin.sum_univ_three,h0,h1,zero_add,zero_add] at h
  fin_cases c
  · exact h0
  · exact h1
  · exact h

abbrev Index := Fin 361 ⊕ Fin 6400
def row : Index → ℕ := Sum.elim (fun j => 40+j.val) (fun j => 401+j.val)
def price : Index → ℚ := Sum.elim (fun j => ((9+j.val+1:ℕ):ℚ))
  (fun j => ((710+j.val+1:ℕ):ℚ)/3)

lemma price_pos (i : Index) : 0 < price i := by
  rcases i with i|i <;> simp only [price,Sum.elim_inl,Sum.elim_inr] <;> positivity

def freePrice (m : ℕ) (i : Index) : ℚ := if row i < 40+m then 0 else (price i)⁻¹

lemma cost_front (m : ℕ) (hm : m ≤ 361) :
    (∑ j : Fin 361, (freePrice m (.inl j))^2) ≤
      (9+(m:ℚ))⁻¹ - (370:ℚ)⁻¹ := by
  let f (x : ℕ) : ℚ := if x < m then 0 else (((9+x+1:ℕ):ℚ)⁻¹)^2
  have e (j : Fin 361) : (freePrice m (.inl j))^2 = f j.val := by
    simp only [freePrice,row,price,Sum.elim_inl,Nat.add_lt_add_iff_left,f]
    split <;> simp
  simp only [e,Fin.sum_univ_eq_sum_range]
  rw [show 361=m+(361-m) by omega,sum_range_add]
  have hz : ∑ j ∈ range m, f j = 0 :=
    sum_eq_zero fun j hj => if_pos (mem_range.mp hj)
  rw [hz,zero_add,←Fin.sum_univ_eq_sum_range]
  have hi := series_bound (9+m) (361-m) (by omega)
  have hf (j : Fin (361-m)) :
      f (m+j.val) = (((9+m+j.val+1:ℕ):ℚ)⁻¹)^2 := by
    unfold f
    rw [if_neg (by omega),Nat.add_assoc 9 m]
  simp only [hf]
  rw [show 9+m+(361-m)=370 by omega] at hi
  push_cast at hi
  push_cast
  exact hi

def charge (m : ℕ) :=
  (9+(m:ℚ))⁻¹ - (370:ℚ)⁻¹ + 9*((710:ℚ)⁻¹ - (7110:ℚ)⁻¹)

lemma cost_all (m : ℕ) (hm : m ≤ 361) :
    (∑ x, (freePrice m x)^2) ≤ charge m := by
  rw [Fintype.sum_sum_type]
  apply add_le_add (cost_front m hm)
  have e (j : Fin 6400) : (freePrice m (.inr j))^2 =
      9 * (((710+j.val+1:ℕ):ℚ)⁻¹)^2 := by
    unfold freePrice
    rw [if_neg (by simp only [row,Sum.elim_inr]; omega)]
    simp only [price,Sum.elim_inr,div_eq_mul_inv]
    ring
  simp only [e, ← mul_sum]
  have h := series_bound 710 6400 (by decide)
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at h
  exact mul_le_mul_of_nonneg_left (h.trans (by norm_num)) (by norm_num)

abbrev Locks (m : ℕ) := (Fin 3 × Fin 2) ⊕ (Fin m × Fin 2)
def lock (u : Rows J) (m : ℕ) : Locks m → Point J :=
  Sum.elim (front u 3) (fun x => test (query u (40+x.1.val) x.2.castSucc))

def meters (u : Rows J) (x : Index × Color) : Point J :=
  (price x.1)⁻¹ • test (query u (row x.1) x.2)

lemma trace (u : Rows J) (m : ℕ) (hm : m ≤ 361) :
    TraceBound (lock u m) (meters u) (charge m) := by
  intro p d hp hd
  let U (x : Index × Color) := freePrice m x.1 • projected p (query u (row x.1) x.2)
  refine ⟨U,?_,?_⟩
  · unfold energy
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, (freePrice m i)^2 * d := by
        apply sum_le_sum
        intro i _
        simp only [U,scale_norm,← mul_sum]
        exact mul_le_mul_of_nonneg_left (row_energy u hp hd (row i)) (sq_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (cost_all m hm) (Nat.cast_nonneg _)
  · intro v hv hz ha
    apply sum_congr rfl
    rintro ⟨i,c⟩ _
    simp only [meters,U,scale_stat,stat_on_live hv hz,freePrice]
    split
    · rename_i h
      have he : 40 ≤ row i := by rcases i with j|j <;> simp only [row,Sum.elim_inl,Sum.elim_inr] <;> omega
      have ht : ∀ z : Fin 2, stat (test (query u (row i) z.castSucc)) v = 0 := by
        intro z
        have hh := ha (.inr (⟨row i-40,by omega⟩,z))
        simp only [lock,Sum.elim_inr,show 40+(row i-40)=row i by omega] at hh
        exact hh
      rw [zero_test u hz _ ht c, mul_zero,mul_zero]
    · rfl

#print axioms trace
end
end Ternary.Quad
