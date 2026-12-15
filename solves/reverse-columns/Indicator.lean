import Overlap
import Projection

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}


def point (r z : Bag) : ℤ := if z = r then 1 else 0

lemma point_sum (r z : Bag) :
    ∑ y ∈ cone z, point r y = if up z r then 1 else 0 := by
  simp [point, Finset.sum_ite_eq',mem_cone]

lemma inj_plug (hw : 1 < w) (hx : High 1 x) (ha : a ∈ x) (hb : b ∈ x)
    (e : plug w x a = plug w x b) : a = b := by
  rcases cons_eq_cons.mp e with ⟨he,_⟩ | ⟨_,r,hr,hs⟩
  · exact Nat.eq_of_mul_eq_mul_left (by omega) he
  have q := (cons_erase ha).trans (cons_erase hb).symm
  rw [hr,hs] at q
  have eq : (a ::ₘ w*b ::ₘ (0 : Bag)) = b ::ₘ w*a ::ₘ 0 := by
    apply add_right_cancel (b:=r)
    simpa only [cons_add, zero_add] using q
  have mem : a ∈ (b ::ₘ w*a ::ₘ (0 : Bag)) := by rw [←eq]; simp
  simp only [mem_cons,notMem_zero,or_false] at mem
  rcases mem with he | he
  · exact he
  have := grow (hx a ha) hw
  rw [mul_comm] at he
  omega

lemma plug_absent (hw : 1 < w) (hx : High 1 x) (h : w ∉ x) (ha : a ∈ x) :
    w ∉ plug w x a := by
  intro he
  rcases mem_cons.mp he with he | he
  · exact (grow hw (hx _ ha)).ne he
  · exact h (mem_of_mem_erase he)

lemma score_distinct (hw : 1 < w) (hx : High 1 x) (h : w ∉ x) :
    score w x = value (w ::ₘ x) + ∑ a ∈ x.toFinset, value (plug w x a) := by
  have hin : Set.InjOn (plug w x) ↑(ports x) := by
    intro a ha b hb e
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · rfl
    · exact (plug_absent hw hx h (mem_toFinset.mp hb) (by rw [←e,start_port hx];simp)).elim
    · exact (plug_absent hw hx h (mem_toFinset.mp ha) (by rw [e,start_port hx];simp)).elim
    · exact inj_plug hw hx (mem_toFinset.mp ha) (mem_toFinset.mp hb) e
  simp only [score,fan,Finset.sum_image hin]
  rw [ports,Finset.sum_insert (by simpa using no_one hx), start_port hx]

lemma fan_marked (hw : 1 < w) (hx : High 1 x) (h : w ∉ x) :
    w ::ₘ r ∈ fan w x ↔ x = r := by
  constructor
  · intro e
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp e
    rcases Finset.mem_insert.mp ha with rfl|ha
    · rw [start_port hx] at he
      exact (cons_inj_right _).mp he
    · exact (plug_absent hw hx h (mem_toFinset.mp ha) (by rw [he];simp)).elim
  · rintro rfl
    exact Finset.mem_image.mpr ⟨1,Finset.mem_insert_self ..,start_port hx⟩

lemma fan_bare (hx : High 1 x) (h : w ∉ t) (u : up (w ::ₘ x) t) :
    t ∈ fan w x ↔ card x = card t := by
  constructor
  · intro e
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp e
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact (h (by rw [start_port hx];simp)).elim
    obtain ⟨y,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp ha)
    simp [plug]
  · intro e
    rcases peel u with ⟨_,_,rfl⟩ | ⟨a,y,g,rfl⟩
    · exact (h (by simp)).elim
    have he := up_same g (by simp only [card_cons] at e ⊢;omega)
    subst x
    exact Finset.mem_image.mpr ⟨a,by simp [ports],by simp [plug]⟩
end
end FactorPoset.Filter
