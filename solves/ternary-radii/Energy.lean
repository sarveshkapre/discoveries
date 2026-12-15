import Bands

/-! Orthogonal restarts with rational coefficients. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section
variable {J I : Type} [Fintype J] [Fintype I] {p q : Point J} {d : ℕ}

def normSq (v : Point J) : ℚ := stat v v

lemma normSq_nonneg (v : Point J) : 0 ≤ normSq v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

lemma stat_sub (a x y : Point J) : stat a (x-y) = stat a x - stat a y := by
  simp [stat,mul_sub,sum_sub_distrib]

lemma stat_comm (v w : Point J) : stat v w = stat w v := by
  simp [stat,mul_comm]

lemma stat_proj (a v w : Point J) (t : ℚ) :
    stat (a - t • v) w = stat a w - t * stat v w := by
  simp [stat,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

lemma normSq_proj (a v : Point J) (t : ℚ) :
    normSq (a - t • v) = normSq a - 2*t * stat a v + t^2 * normSq v := by
  unfold normSq
  rw [stat_proj,stat_comm a,stat_proj,stat_comm v (_ - _),stat_proj,stat_comm v a]
  ring

lemma support_bound (hb : Budget p d) (v : Point J) (b : ℚ) (h : 0 ≤ b)
    (g : ∀ j, (∑ c, v j c * v j c) + b ≤ b * (width p j : ℚ)) :
    normSq v ≤ b * (d : ℚ) := by
  have hs := sum_le_sum (s := univ) (fun j _ => g j)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum, ← Nat.cast_sum,
    total_width] at hs
  unfold Budget at hb
  have hx : ((live p).card : ℚ) ≤ (Fintype.card J : ℚ) + d := by exact_mod_cast hb
  unfold normSq stat
  linarith [mul_le_mul_of_nonneg_left hx h]

omit [Fintype J] in
lemma frozen (hp : Valid p) (hq : Valid q) (hr : Refines q p)
    (j : J) (e : width p j = 1) : q j = p j := by
  obtain ⟨c,hc,he,f⟩ := fixed hp hr hq j e
  funext b
  by_cases ne : b = c
  · rw [ne,hc,he]
  · have hpair := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({b,c} : Finset Color)) (fun t _ _ => hp.nonneg j t)
    rw [sum_pair ne,hp.mass,hc] at hpair
    rw [f b ne]
    linarith [hp.nonneg j b]

lemma move_bound (hp : Valid p) (hq : Valid q) (hr : Refines q p) (hb : Budget p d) :
    normSq (q - p) ≤ 2 * d := by
  apply support_bound hb _ 2 (by norm_num)
  intro j
  by_cases e : width p j = 1
  · simp [Pi.sub_apply,frozen hp hq hr j e,e]
  have hw : (2 : ℚ) ≤ width p j := by
    exact_mod_cast (show 2 ≤ width p j by have := width_pos hp j; omega)
  have h (c : Color) : (q-p) j c * (q-p) j c ≤ p j c + q j c := by
    simp only [Pi.sub_apply]
    nlinarith [hp.nonneg j c,hq.nonneg j c,hp.le j c,hq.le j c]
  have ht := sum_le_sum (s := univ) (fun c _ => h c)
  rw [sum_add_distrib,hp.mass,hq.mass] at ht
  linarith

def centered (p : Point J) (a : J → Color) : Point J := fun j c =>
  if width p j = 1 ∨ p j c = 0 then 0 else test a j c - 1/2

lemma center_bound (hp : Valid p) (hb : Budget p d) (a : J → Color) :
    normSq (centered p a) ≤ (1/2) * d := by
  apply support_bound hb _ (1/2) (by norm_num)
  intro j
  by_cases e : width p j = 1
  · simp [centered,e]
  have hw : (2 : ℚ) ≤ width p j := by
    exact_mod_cast (show 2 ≤ width p j by have := width_pos hp j; omega)
  have h : 4 * ∑ c, centered p a j c * centered p a j c ≤ (width p j : ℚ) := by
    unfold width
    rw [mul_sum, ← sum_boole]
    apply sum_le_sum
    intro c _
    unfold centered test
    split_ifs <;> norm_num
    all_goals tauto
  linarith

lemma center_stat (hp : Valid p) (hq : Valid q) (hr : Refines q p) (a : J → Color) :
    stat (centered p a) (q-p) = stat (test a) (q-p) := by
  apply sum_congr rfl
  intro j _
  have h (c : Color) : centered p a j c * (q-p) j c =
      (test a j c - 1/2) * (q-p) j c := by
    unfold centered
    split
    · next hx =>
      rcases hx with e|e
      · simp [Pi.sub_apply,frozen hp hq hr j e]
      · simp [Pi.sub_apply,e,hr j c e]
    · rfl
  simp only [h,sub_mul,sum_sub_distrib,← mul_sum]
  simp [Pi.sub_apply,sum_sub_distrib,hq.mass,hp.mass,mul_sub]

def energy (U : I → Point J) := ∑ i, normSq (U i)

lemma tight_lower (p q : Point J) (T U : I → Point J) (b : ℚ)
    (h : ∀ i, stat (U i) (q-p) = stat (T i) (q-p)) :
    ((tight p q T b).card : ℚ) * b^2 ≤ ∑ i, (stat (U i) (q-p))^2 := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (tight p q T b))
    (fun i _ _ => sq_nonneg (stat (U i) (q-p))))
  apply sum_le_sum
  intro i hi
  have e := (mem_filter.mp hi).2
  rw [h,stat_sub, ← sq_abs (stat (T i) q - stat (T i) p),e]

#print axioms tight_lower
#print axioms center_stat
end
end Ternary
