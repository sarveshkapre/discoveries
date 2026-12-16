import Powers
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}


def strictCone (w : ℕ) (x : Bag) := (cone (w ::ₘ x)).erase (w ::ₘ x)

def slice (w : ℕ) (x : Bag) := (strictCone w x).filter fun t =>
  card t + 3 = card (w ::ₘ x) ∧ w*4 ∈ t ∧ (∀ a ∈ t, a ≤ w*4) ∧ Krow w t x = -1

def cost (w : ℕ) (x : Bag) (A : Bag → ℝ) :=
  ∑ t ∈ strictCone w x, A t * |(Krow w t x : ℝ)|

namespace Powers
variable {m k l : ℕ}

lemma subset_rest (hk : k < m) {a : ℕ} (h : a ∈ rest m k) : a ∈ base m := by
  simp [selected hk,crossInput,h]

lemma member (hk : k < m) : child m k ∈ slice (mark m) (base m) := by
  have h := minus hk
  have sz : card (child m k) + 3 = card (mark m ::ₘ base m) := by
    simp [child,crossOut,selected hk,crossInput]
  have ne : child m k ≠ mark m ::ₘ base m := by
    intro e;rw [e] at sz;omega
  have hu := Krow_reach (show Krow (mark m) (child m k) (base m) ≠ 0 by omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,mem_cone.mpr hu⟩,
    sz,by simp [child,crossOut],?_,h⟩
  intro a ha
  simp only [child,crossOut,mem_cons] at ha
  have hh := lt_pow hk
  rcases ha with rfl|rfl|rfl|hr
  · omega
  · omega
  · omega
  · have := small m a (subset_rest hk hr)
    omega

lemma distinct (m : ℕ) : Set.InjOn (child m) (↑(Finset.range m)) := by
  intro k hk l hl he
  have lt := lt_pow (Finset.mem_range.mp hk)
  have p : 8*mark k ∈ child m l := by rw [←he];simp [child,crossOut]
  simp only [child,crossOut,mem_cons] at p
  rcases p with h|h|h|h
  · omega
  · omega
  · have a : mark k = mark l := by omega
    have := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
      (show 2^(4*k+4) = 2^(4*l+4) from a)
    omega
  · exact (absent k m (subset_rest (Finset.mem_range.mp hl) h)).elim

theorem many (m : ℕ) : m ≤ (slice (mark m) (base m)).card := by
  have ss : (Finset.range m).image (child m) ⊆ slice (mark m) (base m) := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    exact member (Finset.mem_range.mp hk)
  simpa only [Finset.card_image_of_injOn (distinct m),Finset.card_range]
    using Finset.card_le_card ss

lemma cost_lower (m : ℕ) (A : Bag → ℝ) {c : ℝ} (hc : 0 < c)
    (hn : ∀ t ∈ strictCone (mark m) (base m), 0 ≤ A t)
    (ha : ∀ t ∈ slice (mark m) (base m), c ≤ A t) :
    m*c ≤ cost (mark m) (base m) A := by
  let S := slice (mark m) (base m)
  calc
    _ ≤ (S.card:ℝ)*c := by gcongr;exact many m
    _ = ∑ _t ∈ S, c := by simp
    _ ≤ ∑ t ∈ S, A t * |(Krow (mark m) t (base m) : ℝ)| := by
      refine Finset.sum_le_sum (fun t ht => ?_)
      have eq := (Finset.mem_filter.mp ht).2.2.2.2
      simpa [eq] using ha t ht
    _ ≤ cost (mark m) (base m) A := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      exact fun t ht _ => mul_nonneg (hn t ht) (abs_nonneg _)

theorem obstruction {c : ℝ} (hc : 0 < c) (limit : ℝ) :
    ∃ w x, 1 < w ∧ High 1 x ∧ Below w x ∧ (∃ b : ℕ, (w ::ₘ x).prod = 2^b) ∧
      ∀ A : Bag → ℝ, (∀ t ∈ strictCone w x, 0 ≤ A t) →
        (∀ t ∈ slice w x, c ≤ A t) → limit < cost w x A := by
  obtain ⟨m,hm⟩ := exists_nat_gt (limit/c)
  refine ⟨mark m,base m,big m,high m,small m,total m,?_⟩
  intro A hn ha
  exact ((div_lt_iff₀ hc).mp hm).trans_le (cost_lower m A hc hn ha)

#print axioms many
#print axioms obstruction
end Powers

end
end FactorPoset.Filter
