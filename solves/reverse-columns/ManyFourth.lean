import Fourth
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def mark (v : Bag) := 8*v.prod*v.prod
def scales (v : Bag) := v.map (fun c => 4*c)
def target (v : Bag) := mark v*2 ::ₘ mark v*4 ::ₘ scales v

lemma small_squares (hv : High 4 v) (m : c ∈ v) :
    c ≤ v.prod ∧ 4*c < mark v := by
  have hp : 0 < v.prod := Multiset.prod_pos fun i mi => Nat.zero_lt_of_lt (hv i mi)
  have l := Nat.le_of_dvd hp (dvd_prod m)
  exact ⟨l,by unfold mark;nlinarith⟩

theorem new_term (hw : 1 < w) (bc : 4*c = i) (ad : 2*d = i)
    (cj : c*j = w*2) (dj : d*j = w*4)
    (hi : High 4 (c ::ₘ d ::ₘ j ::ₘ r)) (lt : Below w (supply 2 4 c d j r))
    (sm : i < w) (nx : i ∉ supply 2 4 c d j r) :
    let s := w ::ₘ before c d j r
    let t := output w 2 4 i r
    High 1 s ∧ s ≠ 0 ∧ t ∈ pending s ∧ coeff s t = 1 ∧ i ∉ s ∧ peak s = w ∧
      card s = card t + 4 := by
  intro s t
  have n : 2 < w := lt 2 (by simp [supply])
  have hv := high_down hi (show 1 ≤ 4 by decide)
  have hs : High 1 s := by simp only [s,before,high_cons] at hv ⊢;exact ⟨hw,by decide,by decide,by decide,hv⟩
  have top : ∀ a ∈ before c d j r, a ≤ w := by
    intro a m
    simp only [before,mem_cons] at m
    exact (lt a (by simp only [supply,mem_cons];tauto)).le
  have eq : peak s = w := top_peak top
  have miss : i ∉ s := by
    simp only [s,before,supply,mem_cons] at nx ⊢
    exact fun k => nx (by rcases k with h|h <;> first | omega | tauto)
  have len : card s = card t + 4 := by simp [s,t,before,output]
  have ne : s ≠ 0 := by simp [s]
  have diff : s ≠ t := by intro e;rw [e] at len;omega
  have k : coeff s t = 1 := (coeff_eq top diff).trans (fourth hw bc ad cj dj hi lt sm nx)
  have nz : coeff s t ≠ 0 := by omega
  refine ⟨hs,ne,Finset.mem_filter.mpr ⟨mem_cone.mpr (reaches ne nz).1,nz,?_⟩,k,miss,eq,len⟩
  rintro (o|e)
  · have m : i ∈ Bundles.small (peak s) t := mem_filter.mpr ⟨by simp [t,output],eq.symm ▸ sm.le⟩
    exact miss (mem_of_le o.1 m)
  obtain ⟨_,_,_,_,_,_,_,_,p,q,_⟩ := e
  rw [p,q] at len
  simp [supply,output] at len

theorem witnesses (hv : High 4 v) (nd : v.Nodup) (m : c ∈ v) :
    ∃ s, High 1 s ∧ s ≠ 0 ∧ target v ∈ pending s ∧ coeff s (target v) = 1 ∧
      4*c ∉ s ∧ peak s = mark v ∧ card s = card (target v) + 4 := by
  obtain ⟨r,rfl⟩ := exists_cons_of_mem m
  let w := mark (c ::ₘ r)
  let j := 16*(c*r.prod)*r.prod
  have hc := (high_cons.mp hv).1
  have hp : 0 < r.prod := Multiset.prod_pos fun i mi => Nat.zero_lt_of_lt ((high_cons.mp hv).2 i mi)
  have sm : 4*c < w := (small_squares hv (mem_cons_self c r)).2
  have cj : c*j = w*2 := by simp only [j,w,mark,prod_cons];ring
  have dj : 2*c*j = w*4 := by rw [mul_assoc,cj];ring
  have lj : 4*c < j := by
    unfold j
    have g := Nat.le_mul_of_pos_right c hp
    have h := Nat.le_mul_of_pos_right (16*(c*r.prod)) hp
    omega
  have jw : j < w := by nlinarith
  have hi : High 4 (scales r) := by
    intro a ma
    obtain ⟨b,mb,rfl⟩ := mem_map.mp ma
    have := (high_cons.mp hv).2 b mb
    omega
  have low : Below w (scales r) := by
    intro a ma
    obtain ⟨b,mb,rfl⟩ := mem_map.mp ma
    exact (small_squares hv (mem_cons_of_mem mb)).2
  have h : High 4 (c ::ₘ 2*c ::ₘ j ::ₘ scales r) := by simp only [high_cons];exact ⟨hc,by omega,by omega,hi⟩
  have g : Below w (supply 2 4 c (2*c) j (scales r)) := by
    intro a ma
    simp only [supply,mem_cons] at ma
    rcases ma with e|e|e|e|e|e <;> first | omega | exact low _ e
  have nx : 4*c ∉ supply 2 4 c (2*c) j (scales r) := by
    intro u
    simp only [supply,mem_cons] at u
    rcases u with e|e|e|e|e|e <;> try omega
    obtain ⟨b,mb,k⟩ := mem_map.mp e
    exact (nodup_cons.mp nd).1 (by rwa [show c=b by omega])
  have eq : target (c ::ₘ r) = output w 2 4 (4*c) (scales r) := by
    simp [target,w,output,scales]
  rw [eq]
  exact ⟨_,new_term (by omega : 1 < w) rfl (by omega) cj dj h g sm nx⟩

#print axioms witnesses
end Reverse

end
end FactorPoset.Filter
