import TwoLarge
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


/-- Remove a fixed collection of outputs retained throughout the family. -/
theorem shared (ht : High 1 t) (h : subclass t A) (le : u ≤ t)
    (kept : ∀ s ∈ A, u ≤ s) :
    total A ≤ spread (t-u) * load t / 9 := by
  rcases A.eq_empty_or_nonempty with rfl|non
  · rw [total,Finset.sum_empty]
    exact div_nonneg (mul_nonneg (by unfold spread;positivity) (lnonneg _)) (by norm_num)
  obtain ⟨x,m,maximal⟩ := Finset.exists_max_image A peak non
  obtain ⟨hx,nx,k⟩ := h x m
  obtain ⟨_,_,_,a,b,r,ha,ab,e,_⟩ := pending_structure hx nx k
  have hw := hx _ (top_mem nx)
  have pa := grow hw ha
  have pb := grow hw (ha.trans ab)
  have l : u ≤ r := by
    apply le_iff_count.mpr
    intro i
    by_cases mi : i ∈ u
    · have y := le_peak (mem_of_le (kept x m) mi)
      have v := count_le_of_le i le
      rw [e,count_cons_of_ne (by omega),count_cons_of_ne (by omega)] at v
      exact v
    rw [count_eq_zero.mpr mi];exact Nat.zero_le _
  obtain ⟨z,rfl⟩ := Multiset.le_iff_exists_add.mp l
  let R := peak x*a ::ₘ peak x*b ::ₘ z
  have f : t = u + R := by simp only [e,R,add_cons]
  have fr : t-u = R := by rw [f,add_comm,add_tsub_cancel_right]
  have hr := (high_add.mp (show High 1 (u+R) by rwa [←f])).2
  have hu := (high_add.mp (show High 1 (u+R) by rwa [←f])).1
  let C := A.image (fun s => s-u)
  have g : total C ≤ spread R * load R / 9 := by
    apply two_large hr (show R = peak x*a ::ₘ peak x*b ::ₘ z from rfl)
    intro v mv
    obtain ⟨s,ms,rfl⟩ := Finset.mem_image.mp mv
    obtain ⟨hs,_,p⟩ := h s ms
    have eq : u + (s-u) = s := add_tsub_cancel_of_le (kept s ms)
    have hv : High 1 (s-u) := fun i mi => hs i (mem_of_le tsub_le_self mi)
    have q := (peak_le (show s-u ≤ s from tsub_le_self)).trans (maximal s ms)
    refine ⟨hv,remove_common hv hu ?_,q.trans_lt pa,q.trans_lt pb⟩
    rw [eq,←f]
    exact mem_cone.mp (Finset.mem_filter.mp p).1
  have sub : A ⊆ attach {u} C := by
    intro s ms
    exact Finset.mem_image.mpr ⟨(u,s-u),Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _,Finset.mem_image.mpr ⟨s,ms,rfl⟩⟩,
      add_tsub_cancel_of_le (kept s ms)⟩
  refine (mono sub).trans ((combine _ _).trans ?_)
  rw [show total {u} = load u by simp [total],fr,f,ladd]
  exact (mul_le_mul_of_nonneg_left g (lnonneg _)).trans (le_of_eq (by ring))

#print axioms shared
end Reverse

end
end FactorPoset.Filter
