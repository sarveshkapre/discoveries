import Volume
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def variation (x : Bag) (f : Bag → ℝ) := ∑ s ∈ cone x, toll s * |f s|
def mu (s : Bag) : ℝ := value s

lemma variation_pos (x : Bag) (f : Bag → ℝ) : 0 ≤ variation x f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (toll_ok _) (abs_nonneg _)

lemma evaluate (hs : High 1 s) (f : Bag → ℝ) :
    |f s| ≤ (s.prod:ℝ)^7 * variation s f := by
  have h : toll s * |f s| ≤ variation s f :=
    Finset.single_le_sum (f:=fun t => toll t * |f t|)
      (fun t _ => mul_nonneg (toll_ok _) (abs_nonneg _)) (mem_cone.mpr .refl)
  calc
    _ ≤ (toll s * (s.prod:ℝ)^7) * |f s| :=
      le_mul_of_one_le_left (abs_nonneg _) (lower hs)
    _ = (s.prod:ℝ)^7 * (toll s * |f s|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

variable (G : Bag → Bag → Prop)
def Control : Prop := ∀ (t : Bag) (A : Finset Bag), High 1 t →
  (∀ s ∈ A, High 1 s ∧ s ≠ 0 ∧ G s t) → ∑ s ∈ A, flow s t ≤ 3/4 * toll t

def scanned (x s : Bag) := ∑ t ∈ cone x, accepted G s t

lemma column (c : Control G) (hx : High 1 x) (ne : x ≠ 0) (ht : High 1 t) :
    ∑ s ∈ cone x, toll s * |accepted G s t| ≤ 3/4 * (toll t * |mu t|) := by
  let A := (cone x).filter (fun s => G s t)
  have k : ∀ s ∈ A, High 1 s ∧ s ≠ 0 ∧ G s t := by
    intro s m
    obtain ⟨h,g⟩ := Finset.mem_filter.mp m
    have u := mem_cone.mp h
    exact ⟨high_mono hx u,card_pos.mp (nonzero_up (card_pos.mpr ne) u),g⟩
  calc
    _ = ∑ s ∈ A, flow s t * |mu t| := by
      unfold A
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases g : G s t <;> simp [accepted,g,piece,abs_mul,flow,mu,mul_assoc]
    _ ≤ _ := by
      rw [←Finset.sum_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (c t A ht k) (abs_nonneg _)

theorem contraction (c : Control G) (hx : High 1 x) (ne : x ≠ 0) :
    variation x (scanned G x) ≤ 3/4 * variation x mu := by
  calc
    _ ≤ ∑ s ∈ cone x, ∑ t ∈ cone x, toll s * |accepted G s t| := by
      apply Finset.sum_le_sum
      intro s _
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (toll_ok s)
    _ ≤ _ := by
      rw [Finset.sum_comm,variation,Finset.mul_sum]
      exact Finset.sum_le_sum fun t m => column G c hx ne (high_mono hx (mem_cone.mp m))

#print axioms evaluate
#print axioms contraction
end Reverse

end
end FactorPoset.Filter
