import ObstructShared
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


lemma protected_mass (ht : High 1 t)
    (h : ∀ s ∈ A, High 1 s ∧ up s t) (le : u ≤ t) (kept : ∀ s ∈ A, u ≤ s) :
    total A ≤ spread (t-u) * load t := by
  obtain ⟨R,f⟩ := Multiset.le_iff_exists_add.mp le
  have fr : t-u = R := by rw [f,add_comm,add_tsub_cancel_right]
  obtain ⟨hu,hr⟩ := high_add.mp (show High 1 (u+R) by rwa [←f])
  let C := A.image (fun s => s-u)
  obtain ⟨D,cv,b⟩ := all_roots R hr
  have subC : C ⊆ D := by
    intro v mv
    obtain ⟨s,ms,rfl⟩ := Finset.mem_image.mp mv
    obtain ⟨hs,p⟩ := h s ms
    have eq : u + (s-u) = s := add_tsub_cancel_of_le (kept s ms)
    have hv : High 1 (s-u) := fun i mi => hs i (mem_of_le tsub_le_self mi)
    apply cv _ hv
    apply remove_common hv hu
    rw [eq,←f]
    exact p
  have g := (mono subC).trans b
  have sub : A ⊆ attach {u} C := by
    intro s ms
    exact Finset.mem_image.mpr ⟨(u,s-u),Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _,Finset.mem_image.mpr ⟨s,ms,rfl⟩⟩,
      add_tsub_cancel_of_le (kept s ms)⟩
  refine (mono sub).trans ((combine _ _).trans ?_)
  rw [show total {u} = load u by simp [total],fr,f,ladd]
  exact (mul_le_mul_of_nonneg_left g (lnonneg _)).trans (le_of_eq (by ring))


def via (u s z t : Bag) :=
  Exchange z t ∧ up s z ∧ u ≤ z ∧ u ≤ s ∧
  |(coeff s t:ℝ)| * spread (z-u) ≤ 12 * 2^(card s-card z)

lemma group_cost (hz : High 1 z) (e : Exchange z t)
    (h : ∀ s ∈ A, High 1 s ∧ via u s z t) (le : u ≤ z) :
    ∑ s ∈ A, flow s t ≤ 12 * (bulk z / 8^(card t+3)) := by
  obtain ⟨w,a,b,c,d,i,j,r,f,g,_⟩ := e
  have len : card z = card t+3 := by simp [f,g,supply,output]
  have L := protected_mass hz (A:=A) (fun s m => ⟨(h s m).1,(h s m).2.2.1⟩)
    le (fun s m => (h s m).2.2.2.2.1)
  have p : 0 < spread (z-u) := by unfold spread;positivity
  rw [←len,←toll_eq]
  apply le_of_mul_le_mul_right _ p
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ s ∈ A, load s * 12 / 2^card z := by
      apply Finset.sum_le_sum
      intro s m
      obtain ⟨_,_,k,_,_,cost⟩ := h s m
      rw [flow,mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left cost (toll_ok _))
      rw [toll,pow_sub₀ 2 (by norm_num : (2:ℝ) ≠ 0) (up_card k)]
      exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [←Finset.sum_div,←Finset.sum_mul,toll]
      change total A * 12 / _ ≤ _
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right L
        (by norm_num : (0:ℝ) ≤ 12)) (by positivity)).trans (le_of_eq (by ring))

variable (V : Bag → Bag → Bag)
def ViaExchange (s t : Bag) := ∃ z, via (V z t) s z t

theorem bridge_cost (ht : High 1 t) (h : ∀ s ∈ A, High 1 s ∧ ViaExchange V s t) :
    ∑ s ∈ A, flow s t ≤ 12/512 * toll t := by
  have get : ∀ s ∈ A, ∃ z, via (V z t) s z t := fun s m => (h s m).2
  choose! Z g using get
  have shape : ∀ z ∈ A.image Z, High 1 z ∧ Exchange z t := by
    intro z m
    obtain ⟨s,k,rfl⟩ := Finset.mem_image.mp m
    exact ⟨high_mono (h s k).1 (g s k).2.1,(g s k).1⟩
  have maps : ∀ s ∈ A, Z s ∈ A.image Z := fun s m => Finset.mem_image_of_mem Z m
  rw [←Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ z ∈ A.image Z, 12 * (bulk z / 8^(card t+3)) := by
      apply Finset.sum_le_sum
      intro z m
      apply group_cost (u:=V z t) (shape z m).1 (shape z m).2
      · intro s ms
        obtain ⟨k,rfl⟩ := Finset.mem_filter.mp ms
        exact ⟨(h s k).1,g s k⟩
      obtain ⟨s,k,rfl⟩ := Finset.mem_image.mp m
      exact (g s k).2.2.1
    _ ≤ _ := by
      rw [←Finset.mul_sum,←Finset.sum_div,toll_eq]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (exchange_bulk ht shape) (by positivity)) (by norm_num : (0:ℝ) ≤ 12)).trans ?_
      rw [pow_add]
      exact le_of_eq (by field_simp;ring)

#print axioms bridge_cost
end Reverse

end
end FactorPoset.Filter
