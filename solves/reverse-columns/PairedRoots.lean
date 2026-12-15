import TripleMeet
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def Pairing (x : Bag) (a q i : ℕ) := ∃ c d j n : ℕ,
  x = a ::ₘ c ::ₘ d ::ₘ j ::ₘ n ::ₘ 0 ∧ c*d = q ∧ j*n = i

theorem pairing (sz : card x = 5) (nq : b ∉ x) (ni : i ∉ x)
    (h : up x (b ::ₘ a ::ₘ i ::ₘ 0)) : Pairing x a b i := by
  obtain ⟨u,y,rfl,p,q⟩ := isolate h
  rw [cons_swap] at q
  obtain ⟨v,z,rfl,r,l⟩ := isolate q
  have m : b ∉ u := fun k => nq (by simp [k])
  have n : i ∉ v := fun k => ni (by simp [k])
  have p1 : 2 ≤ card u := by
    by_contra! e
    exact m (by rw [up_same p (by simp;omega)];simp)
  have r1 : 2 ≤ card v := by
    by_contra! e
    exact n (by rw [up_same r (by simp;omega)];simp)
  have l1 := up_card l
  simp only [card_add,card_cons,card_zero] at sz l1
  have ez := up_same l (by simp;omega)
  obtain ⟨c,d,e,f⟩ := split_new (up_adj p (by simp;omega)) m
  obtain ⟨j,k,g,o⟩ := split_new (up_adj r (by simp;omega)) n
  exact ⟨c,d,j,k,by rw [e,g,ez];simp only [cons_add,zero_add,cons_swap],f,o⟩

lemma pair_member (h : Pairing x a b i) : a ∈ x := by
  obtain ⟨_,_,_,_,rfl,_⟩ := h
  simp

lemma relocate (ab : a ≠ b) (hb : 1 < b) (m : b ∈ x) (h : Pairing x a (w*b) i)
    (no : ¬up x (w ::ₘ a ::ₘ b ::ₘ i ::ₘ 0)) :
    ∃ c j k : ℕ, x = a ::ₘ b ::ₘ c ::ₘ j ::ₘ k ::ₘ 0 ∧ b*c = i ∧ j*k = w*b := by
  obtain ⟨c,d,j,k,rfl,cd,jk⟩ := h
  simp only [mem_cons,notMem_zero,or_false] at m
  rcases m with e|e|e|e|e
  · exact (ab e.symm).elim
  · subst c
    rw [mul_comm] at cd
    have eq := Nat.eq_of_mul_eq_mul_right (show 0<b by omega) cd
    apply (no _).elim
    subst d
    simpa only [jk,cons_swap] using stay (stay (stay (join j k 0).reach b) a) w
  · subst d
    have eq := Nat.eq_of_mul_eq_mul_right (show 0<b by omega) cd
    apply (no _).elim
    subst c
    simpa only [jk,cons_swap] using stay (stay (stay (join j k 0).reach b) a) w
  · subst j;exact ⟨k,c,d,by simp only [cons_swap],jk,cd⟩
  · subst k;exact ⟨j,c,d,by simp only [cons_swap],(mul_comm _ _).trans jk,cd⟩

#print axioms pairing
#print axioms relocate
end Reverse

end
end FactorPoset.Filter
