import ManyFourth
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


/-- No one common part can certify even the indicated loss-four terms. -/
theorem escape (hv : High 4 v) (nd : v.Nodup) (size : 9 ≤ card v) (u : Bag) :
    ∃ s, High 1 s ∧ s ≠ 0 ∧ target v ∈ pending s ∧ coeff s (target v) = 1 ∧
      card s = card (target v) + 4 ∧ ¬Fits u s (target v) := by
  by_contra! h
  have get : ∀ c ∈ v, 4*c ∉ u := by
    intro c m
    obtain ⟨s,hs,n,p,k,absent,_,l⟩ := witnesses hv nd m
    exact fun e => absent (mem_of_le (h s hs n p k l).2.1 e)
  let f := fun c : ℕ => 4*c
  have sub : v.toFinset.image f ⊆ composites (target v-u) := by
    intro i m
    obtain ⟨c,mc,rfl⟩ := Finset.mem_image.mp m
    have c0 := mem_toFinset.mp mc
    have g := hv c c0
    have y : 4*c ∈ target v := by
      apply mem_cons_of_mem
      apply mem_cons_of_mem
      exact mem_map.mpr ⟨c,c0,rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply mem_toFinset.mpr
      apply count_pos.mp
      change 0 < count (4*c) (target v-u)
      rw [count_sub,count_eq_zero.mpr (get c c0),tsub_zero]
      exact count_pos.mpr y
    intro prime
    have q := prime.eq_one_or_self_of_dvd 4 (dvd_mul_right 4 c)
    unfold f at q
    omega
  have b := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (show Function.Injective f from
    fun _ _ e => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) e),
    toFinset_card_of_nodup nd] at b
  obtain ⟨c,m⟩ := card_pos_iff_exists_mem.mp (show 0 < card v by omega)
  obtain ⟨s,hs,n,p,k,_,_,l⟩ := witnesses hv nd m
  have cost := (h s hs n p k l).2.2
  rw [k,Int.cast_one,abs_one,one_mul,l,add_tsub_cancel_left] at cost
  have big : (3/2:ℝ)^9 ≤ spread (target v-u) :=
    pow_le_pow_right₀ (by norm_num) (size.trans b)
  exact (by norm_num : ¬(3/2:ℝ)^9 ≤ 2 * 2^4) (big.trans cost)

theorem common_part_fails : ¬(∀ t : Bag, ∃ u : Bag,
    ∀ s : Bag, High 1 s → s ≠ 0 → t ∈ pending s → Fits u s t) := by
  intro h
  let v : Bag := ↑([5,6,7,8,9,10,11,12,13] : List ℕ)
  obtain ⟨u,m⟩ := h (target v)
  obtain ⟨s,g,n,p,_,_,fail⟩ := escape (v:=v)
    (by simp [v,High]) (by decide) (by decide) u
  exact fail (m s g n p)

#print axioms escape
#print axioms common_part_fails
end Reverse

end
end FactorPoset.Filter
