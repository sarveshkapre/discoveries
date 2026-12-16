import ThreeRows

/-! Different tolerances on a single restart pass. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J I K : Type} [Fintype J] [Fintype I] [Fintype K] {p : Point J} {d : ℕ}

lemma scale_stat (a : ℚ) (v p : Point J) : stat (a • v) p = a * stat v p := by
  simp [stat, mul_sum, mul_assoc]

lemma scale_norm (a : ℚ) (v : Point J) : normSq (a • v) = a^2 * normSq v := by
  unfold normSq
  rw [scale_stat,stat_comm,scale_stat]
  ring

lemma square_bound (a : ℕ) (ha : 0 < a) :
    ((↑(a+1 : ℕ) : ℚ)⁻¹)^2 ≤ (a : ℚ)⁻¹ - (↑(a+1 : ℕ) : ℚ)⁻¹ := by
  have h : (0 : ℚ) < a := by exact_mod_cast ha
  push_cast
  field_simp
  linarith

lemma series_bound (a n : ℕ) (ha : 0 < a) :
    (∑ i : Fin n, ((↑(a+i.val+1 : ℕ) : ℚ)⁻¹)^2) ≤
      (a : ℚ)⁻¹ - (↑(a+n : ℕ) : ℚ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,← Nat.add_assoc]
    linarith [square_bound (a+n) (by omega)]


def supp (p : Point J) (j : J) : Finset Color := univ.filter fun z => p j z ≠ 0

def coef (S : Finset Color) (y z : Color) : ℚ :=
  if z ∈ S then delta y z - (if y ∈ S then 1 / (S.card : ℚ) else 0) else 0

lemma support_norm (S : Finset Color) (h : 0 < S.card) :
    (∑ y, ∑ z, coef S y z * coef S y z) + 1 = (S.card : ℚ) := by
  have hn : (0 : ℚ) < S.card := by exact_mod_cast h
  have hv (y : Color) : ∑ z, coef S y z * coef S y z =
      if y ∈ S then 1 - 1 / (S.card : ℚ) else 0 := by
    by_cases hy : y ∈ S
    · have he (z : Color) : coef S y z * coef S y z =
          (if y = z then 1 - 2 / (S.card : ℚ) else 0) +
          (if z ∈ S then 1 / (S.card : ℚ)^2 else 0) := by
        by_cases ey : y = z
        · subst z
          simp [coef,delta,hy]
          ring
        · by_cases hz : z ∈ S <;> simp [coef,delta,hy,hz,ey]
          ring
      simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,if_true,if_pos hy]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      field_simp
      ring
    · rw [if_neg hy]
      apply sum_eq_zero
      intro z _
      by_cases e : y = z
      · subst z
        simp [coef,hy]
      · simp [coef,delta,e,hy]
  simp only [hv]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  field_simp
  ring

def projected (p : Point J) (a : J → Color) : Point J :=
  fun j c => coef (supp p j) (a j) c

lemma projected_stat {q : Point J} (hp : Valid p) (hq : Valid q) (hr : Refines q p)
    (a : J → Color) : stat (projected p a) (q-p) = stat (test a) (q-p) := by
  apply sum_congr rfl
  intro j _
  let m := if a j ∈ supp p j then 1 / ((supp p j).card : ℚ) else 0
  have h (c : Color) : projected p a j c * (q-p) j c =
      (test a j c - m) * (q-p) j c := by
    by_cases e : c ∈ supp p j
    · simp [projected,coef,e,delta,test,m,eq_comm]
    · have he : p j c = 0 := by simpa [supp] using e
      simp [Pi.sub_apply,he,hr j c he]
  simp only [h,sub_mul,sum_sub_distrib,← mul_sum]
  simp [Pi.sub_apply,sum_sub_distrib,hq.mass,hp.mass,mul_sub]

lemma row_energy (u : Rows J) (hp : Valid p) (hb : Budget p d) (i : ℕ) :
    ∑ c, normSq (projected p (query u i c)) ≤ (d : ℚ) := by
  have h (j : J) : (∑ c, ∑ z, projected p (query u i c) j z * projected p (query u i c) j z)
      + 1 = (width p j : ℚ) := by
    rw [Fintype.sum_equiv (Equiv.subLeft (u i j))
      (fun c => ∑ z, projected p (query u i c) j z * projected p (query u i c) j z)
      (fun y => ∑ z, coef (supp p j) y z * coef (supp p j) y z) (fun _ => rfl)]
    exact support_norm (supp p j) (width_pos hp j)
  have hs := sum_congr (s₂ := univ) rfl (fun j _ => h j)
  rw [sum_add_distrib,sum_const,nsmul_one,card_univ,← Nat.cast_sum,total_width,sum_comm] at hs
  unfold Budget at hb
  have hx : ((live p).card : ℚ) ≤ (Fintype.card J : ℚ) + d := by exact_mod_cast hb
  unfold normSq stat
  linarith

#print axioms row_energy

theorem rows_round (hp : Valid p) (hd : 0 < d) (hbd : Budget p d)
    (u : Rows J) (idx : I → ℕ) (b : I → ℚ) (hb : ∀ i, 0 < b i) (A : K → Point J) (t : ℕ)
    (limit : (d : ℚ)^2 * (∑ i, (b i)⁻¹ ^ 2) ≤ (t : ℚ) * (t+1)) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (A k) q = stat (A k) p) ∧
      (∀ i c, |massAt u q (idx i) c - massAt u p (idx i) c| ≤ b i) ∧
      Budget q (Fintype.card K + 1 + t) := by
  let U := fun x : I × Color => (b x.1)⁻¹ • projected p (query u (idx x.1) x.2)
  let S := fun x : I × Color => (b x.1)⁻¹ • test (query u (idx x.1) x.2)
  let A' : Option K → Point J := fun k => Option.elim k (loss p) A
  have hl : (d : ℚ) * energy U ≤ (t : ℚ)*(t+1)*1^2 := by
    have hs : energy U ≤ (∑ i, (b i)⁻¹ ^ 2) * d := by
      unfold energy U
      rw [sum_mul,Fintype.sum_prod_type]
      apply sum_le_sum
      intro i _
      simp only [scale_norm,← mul_sum]
      exact mul_le_mul_of_nonneg_left (row_energy u hp hbd _) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℚ) d)]
  have same (q : Point J) (hq : Valid q) (hr : Refines q p) (x : I × Color) :
      stat (U x) (q-p) = stat (S x) (q-p) := by
    unfold U S
    rw [scale_stat,scale_stat,projected_stat hp hq hr]
  obtain ⟨q,hq,g,hf,hw,hs⟩ := restart hp hd hbd (by norm_num : (0 : ℚ) < 1) S t A' U
    (fun q hq hr _ => same q hq hr) (fun w h => h none) hl
  rw [Fintype.card_option] at hs
  refine ⟨q,hq,g,fun k => hf (some k),?_,hs⟩
  intro i c
  have h := hw (i,c)
  unfold S at h
  rw [scale_stat,scale_stat,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (hb i)),
    inv_mul_le_iff₀ (hb i),mul_one] at h
  exact h

#print axioms rows_round
end
end Ternary
