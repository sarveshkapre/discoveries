import ColumnTest
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def composites (t : Bag) := t.toFinset.filter (fun a => ¬ Nat.Prime a)

def spread (t : Bag) := (3/2:ℝ)^(composites t).card

lemma composites_mono (h : r ≤ t) : composites r ⊆ composites t := by
  intro i m
  obtain ⟨k,p⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨mem_toFinset.mpr (mem_of_le h (mem_toFinset.mp k)),p⟩

lemma spread_mono (h : r ≤ t) : spread r ≤ spread t :=
  pow_le_pow_right₀ (by norm_num) (Finset.card_le_card (composites_mono h))

lemma rigid (hx : High 1 x) (ht : up x t) (p : ∀ a ∈ t, Nat.Prime a) :
    x = t := by
  induction t using Multiset.induction_on generalizing x with
  | empty =>
    by_contra e
    simpa using nonzero_up (card_pos.mpr e) ht
  | cons a r ih =>
    obtain ⟨u,v,rfl,h,k⟩ := isolate ht
    obtain ⟨hu,hv⟩ := high_add.mp hx
    have z := ih hv k (fun b m => p b (by simp [m]))
    have l := up_card h
    obtain ⟨b,m⟩ := card_pos_iff_exists_mem.mp (show 0 < card u by simp at l;omega)
    have e : u.prod = a := by simpa using up_prod h
    have d := (p a (by simp)).eq_one_or_self_of_dvd b (by rw [←e];exact dvd_prod m)
    have b1 := hu b m
    have f : b = a := d.resolve_left (by omega)
    subst b
    obtain ⟨y,rfl⟩ := exists_cons_of_mem m
    have j : y = 0 := by
      by_contra n
      have g := grow b1 (greater (high_cons.mp hu).2 n)
      rw [prod_cons] at e
      omega
    simp [j,z]

lemma forced_split (hx : High 1 x) (h : up x (a ::ₘ r)) (d : count a x ≤ count a r) :
    ∃ u v, x = u+v ∧ High 1 u ∧ u.prod = a ∧ 2 ≤ card u ∧ High 1 v ∧ up v r := by
  induction x using (measure Multiset.card).wf.induction generalizing r with
  | h x ih =>
    by_cases m : a ∈ x
    · obtain ⟨y,rfl⟩ := exists_cons_of_mem m
      obtain ⟨ha,hy⟩ := high_cons.mp hx
      rw [count_cons_self] at d
      have n := count_pos.mp (show 0 < count a r by omega)
      obtain ⟨t,rfl⟩ := exists_cons_of_mem n
      rw [count_cons_self] at d
      obtain ⟨u,v,e,f,g,k,l,p⟩ := ih y (by change card y < card (a ::ₘ y);simp)
        hy (cancel_common (by omega) hy h) (by omega)
      exact ⟨u,a ::ₘ v,by rw [e,add_cons],f,g,k,high_cons.mpr ⟨ha,l⟩,stay p a⟩
    obtain ⟨u,v,rfl,q,p⟩ := isolate h
    have l : 2 ≤ card u := by
      by_contra! b
      exact m (by rw [up_same q (by simp;omega)];simp)
    exact ⟨u,v,rfl,(high_add.mp hx).1,by simpa using up_prod q,l,(high_add.mp hx).2,p⟩

#print axioms forced_split
end Reverse

end
end FactorPoset.Filter
