import Scale
namespace Strip
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {u : ℕ → ℤ} {s t n : ℕ} {y : ℤ}

def U (u : ℕ → ℤ) (n : ℕ) := ((range n).filter (Up u)).card
def W (u : ℕ → ℤ) (n : ℕ) := ((range n).filter (Hit u)).card
def E (u : ℕ → ℤ) (n : ℕ) := ((range n).filter fun i => Up u i ∧ ¬Hit u i).card
def D (u : ℕ → ℤ) (n : ℕ) := ((range n).filter fun i => u (i+1)=u i-1).card
def InBand (u : ℕ → ℤ) (n : ℕ) (b : ℤ) (H : ℕ) :=
  ∀ i ≤ n, b ≤ u i ∧ u i ≤ b+H

lemma parts (h : Walk u n) :
    U u n + D u n = n ∧ W u n + E u n = U u n ∧ u n - u 0 = (U u n : ℤ) - D u n := by
  have tot : U u n + D u n = n := by
    apply Nat.cast_injective (R:=ℤ)
    rw [Nat.cast_add]
    unfold U D
    rw [← sum_boole,← sum_boole, ← sum_add_distrib]
    trans ∑ _i ∈ range n, (1:ℤ)
    · refine sum_congr rfl fun i hi => ?_
      have a := h i (mem_range.mp hi)
      unfold Up; split_ifs <;> omega
    simp
  refine ⟨tot,?_,?_⟩
  · apply Nat.cast_injective (R:=ℤ)
    rw [Nat.cast_add]
    unfold W E U
    rw [← sum_boole,← sum_boole,← sum_boole,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have he : Hit u i → Up u i := fun w => w.1
    split_ifs <;> first | rfl | tauto
  · unfold U D
    rw [← sum_boole,← sum_boole]
    rw [← sum_sub_distrib,← sum_range_sub u n]
    refine sum_congr rfl fun i hi => ?_
    have a := h i (mem_range.mp hi)
    unfold Up; split_ifs <;> simp <;> omega

lemma ceiling (i : ℕ) (hu : Up u i) (b : ℤ) (k : ℕ) (lo : b ≤ u i) (hi : u i ≤ b+k) :
    pot u i (b+k) ≤ (if ¬ Hit u i then 27/5 * R^k else 0) - 3 := by
  let d := b+(k:ℤ)-u i
  have d0 : 0 ≤ d := by unfold d; omega
  have dd : (0:ℚ) ≤ (d:ℚ) := by exact_mod_cast d0
  have hp : R^d.toNat ≤ R^k :=
    pow_le_pow_right₀ (by norm_num [R]) (by unfold d; omega)
  have he : (1:ℚ) ≤ R^k := one_le_pow₀ (by norm_num [R])
  simp only [pot,if_pos hu,← show d = b+(k:ℤ)-u i from rfl,
     if_neg (show ¬ d < -1 by omega),if_neg (show d ≠ -1 by omega)]
  by_cases g : Hit u i <;> simp only [g,not_true_eq_false,not_false_eq_true,if_true,if_false] <;>
    split_ifs <;> linarith

theorem upper (h : Walk u n) {b : ℤ} {k : ℕ} (band : InBand u n b (k+1)) :
    (U u n:ℚ) ≤ (9/5)*R^k*E u n := by
  have p := positive h b (fun i hi => (band i hi.le).1) (k+2)
  rw [show b-2+((k+2:ℕ):ℤ)=b+k by omega] at p
  have e : (0:ℚ) ≤ ∑ i ∈ range n,
      ((27/5*R^k)*(if Up u i ∧ ¬Hit u i then 1 else 0) -
       3*(if Up u i then 1 else 0)) := by
    refine p.trans (sum_le_sum fun i hi => ?_)
    have t := mem_range.mp hi
    have r := band i t.le
    have v := band (i+1) t
    by_cases a : Up u i
    · have he := ceiling i a b k r.1 (by unfold Up at a;omega)
      simpa [a, mul_ite] using he
    simp [pot,a]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole] at e
  unfold U E; linarith

theorem cutoff (h : Walk u n) {b : ℤ} {k : ℕ} (band : InBand u n b (k+1))
    (bad : D u n < W u n) :
    (n:ℚ) < (18/5)*R^k*k := by
  obtain ⟨a,c,d⟩ := parts h
  have x := band n le_rfl
  have z := band 0 (Nat.zero_le _)
  have ce : (E u n:ℚ) ≤ k := by exact_mod_cast (show E u n ≤ k by omega)
  have lt : (n:ℚ) < 2*U u n := by exact_mod_cast (show n < 2*U u n by omega)
  have p := (upper h band).trans (mul_le_mul_of_nonneg_left ce (by unfold R; positivity))
  linarith
end
end Strip
#print axioms Strip.parts
#print axioms Strip.upper
#print axioms Strip.cutoff
