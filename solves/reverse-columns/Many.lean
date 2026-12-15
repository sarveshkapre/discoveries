import PrimeCost
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Slots
variable {p q : ℕ} {S D E P : Finset ℕ}

open FactorPoset.Filter.Tree
variable {k N : ℕ}

lemma component (hw : w.Prime) (hp : Suitable w P) (sub : S ⊆ P)
    (size : S.card = k) (hk : 4 ≤ k) (bd : ∀ a ∈ P, a ≤ N) (hn : 1 ≤ N) :
    1/((N:ℝ)^3 * 6^k) ≤ ticket w (input w k P) (result w P S) := by
  have upper : peak (result w P S) ≤ w*N := by
    apply Finset.sup_le
    intro d m
    change d ≤ w*N
    rcases mem_add.mp (mem_toFinset.mp m) with u|u
    · obtain ⟨p,v,rfl⟩ := mem_map.mp u
      exact Nat.mul_le_mul_left w (bd _ (sub v))
    rcases mem_add.mp u with u'|u'
    · exact (bd d (Finset.mem_sdiff.mp u').1).trans (Nat.le_mul_of_pos_left N hw.pos)
    exact (bd d u').trans (Nat.le_mul_of_pos_left N hw.pos)
  obtain ⟨a,m⟩ : S.Nonempty := Finset.card_ne_zero.mp (by omega)
  have l := le_peak ((detectable hw hp S (sub m)).mpr m)
  have pos : 0 < (peak (result w P S):ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.mul_pos hw.pos (hp _ (sub m)).1.pos) l
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have pw : 0 < (w:ℝ) := by exact_mod_cast hw.pos
  rw [price hw hp sub size (by omega),←div_div]
  have v : 1/(N:ℝ) ≤ (w:ℝ)/peak (result w P S) := by
    rw [div_le_div_iff₀ n pos,one_mul]
    exact_mod_cast upper
  rw [← one_pow 3, ← div_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) v 3) (by positivity)

lemma nonnegative (hw : 1 < w) (hx : High 1 x) (h : t ∈ tailTerms w x) :
    0 ≤ ticket w x t := by
  have u := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
    (Finset.mem_filter.mp h).1).1).1).2
  have hs := high_cons.mpr ⟨hw,hx⟩
  have ht := bulk_pos (high_mono hs (Krow_reach u))
  have p := bulk_pos hs
  unfold ticket fare
  positivity

def layer (w k : ℕ) (x : Bag) := (tailTerms w x).filter fun t => card (w ::ₘ x) = card t + k

theorem lower (hw : w.Prime) (hp : Suitable w P) (hk : 4 ≤ k)
    (bd : ∀ a ∈ P, a ≤ N) (hn : 1 ≤ N) :
    (P.card.choose k:ℝ) / ((N:ℝ)^3 * 6^k) ≤
      ∑ t ∈ layer w k (input w k P), ticket w (input w k P) t := by
  let T := (Finset.powersetCard k P).image (result w P)
  have ss : T ⊆ layer w k (input w k P) := by
    intro t m
    obtain ⟨S,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨s,k'⟩ := Finset.mem_powersetCard.mp h
    exact Finset.mem_filter.mpr ⟨in_tail hw hp s k' hk,loss s k' (by omega)⟩
  calc
    _ = ∑ _t ∈ T, 1/((N:ℝ)^3 * 6^k) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_image_of_injOn (distinct hw hp k),
          Finset.card_powersetCard,mul_one_div]
    _ ≤ ∑ t ∈ T, ticket w (input w k P) t := by
      apply Finset.sum_le_sum
      intro t m
      obtain ⟨S,h,rfl⟩ := Finset.mem_image.mp m
      obtain ⟨s,k'⟩ := Finset.mem_powersetCard.mp h
      exact component hw hp s k' hk bd hn
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ss
       (fun _ h _ => nonnegative hw.one_lt (in_high hw hp k) (Finset.mem_filter.mp h).1)

#print axioms lower
end Slots

end
end FactorPoset.Filter
