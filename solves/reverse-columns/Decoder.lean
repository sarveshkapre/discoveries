import FourObstruction
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Bundles
variable {p q : ℕ} {S D E P : Finset ℕ}

def unpack (w a : ℕ) : List ℕ := if w<a then [w, a/w] else [a]
def expand (w : ℕ) (s : Bag) : Bag := s.bind fun a => (unpack w a : Bag)
def large (w : ℕ) (s : Bag) := s.filter (w<·)
def small (w : ℕ) (s : Bag) := s.filter (·≤w)
def Valid (w : ℕ) (s : Bag) := ∀ a ∈ large w s, w ∣ a
def score (w : ℕ) (s : Bag) := card s - count w s

lemma score_cons (a w : ℕ) (s : Bag) :
    score w (a ::ₘ s) = score w s + if a=w then 0 else 1 := by
  have := count_le_card w s
  unfold score
  rw [card_cons,count_cons]
  split_ifs <;> omega

lemma exp_small (h : a ≤ w) : expand w (a ::ₘ s) = a ::ₘ expand w s := by
  simp [expand,unpack,h.not_gt]

lemma exp_big (h : w<a) : expand w (a ::ₘ s) = w ::ₘ (a/w) ::ₘ expand w s := by
  rw [expand,cons_bind,unpack,if_pos h]
  change (w ::ₘ a/w ::ₘ (0:Bag)) + _ = _
  rw [cons_add,cons_add,zero_add];rfl

lemma exp_add (w : ℕ) (s t : Bag) : expand w (s+t) = expand w s + expand w t :=
  add_bind _ _ _

lemma plain (h : ∀ a ∈ s, a ≤ w) : expand w s = s ∧ large w s = 0 ∧ Valid w s := by
  have z : large w s = 0 := by
    apply eq_zero_of_forall_notMem
    intro a ha
    exact (mem_filter.mp ha).2.not_ge (h _ (mem_filter.mp ha).1)
  refine ⟨?_,z,by simp [Valid,z]⟩
  clear z
  induction s using Multiset.induction_on with
  | empty => simp [expand]
  | cons a r ih =>
    rw [exp_small (h a (by simp)),ih (fun b m => h b (by simp [m]))]

lemma good_step (hw : 1 < w) (hs : High 1 s) (h : step s t)
    (top : Below (w*w) t) :
    score w t ≤ score w s ∧
    (score w t = score w s → expand w s = expand w t ∧ large w s ≤ large w t ∧
      (Valid w s → Valid w t)) := by
  obtain ⟨a,b,r,rfl,rfl⟩ := h
  have l := top (a*b) (by simp)
  simp only [high_cons] at hs
  rw [score_cons,score_cons,score_cons]
  by_cases ea : a=w
  · subst a
    have lt : b<w := Nat.lt_of_mul_lt_mul_left l
    have big := grow hw hs.2.1
    simp only [if_neg lt.ne,if_neg big.ne',exp_small le_rfl,exp_small lt.le,exp_big big,Nat.mul_div_cancel_left b (by omega : 0<w)]
    simp [Valid,large,lt.not_gt,big]
    exact le_cons_self _ _
  by_cases eb : b=w
  · subst b
    rw [mul_comm] at l
    have lt : a<w := Nat.lt_of_mul_lt_mul_left l
    have big := grow hw hs.1
    rw [mul_comm]
    simp only [if_neg lt.ne,if_neg big.ne',exp_small le_rfl,exp_small lt.le,exp_big big,Nat.mul_div_cancel_left a (by omega : 0<w)]
    rw [cons_swap a w]
    simp [Valid,large,lt.not_gt,big]
    exact le_cons_self _ _
  simp only [if_neg ea,if_neg eb]
  split_ifs <;> exact ⟨by omega,fun e => by omega⟩

lemma cap_down (hs : High 1 s) (h : up s t) (top : Below a t) : Below a s := by
  intro b m
  obtain ⟨d,u,v⟩ := Slots.goes_into h m
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.zero_lt_of_lt (high_mono hs h d u)) v) (top d u)

lemma chain (hw : 1 < w) (hs : High 1 s) (h : up s t) (top : Below (w*w) t) :
    score w t ≤ score w s ∧
    (score w t = score w s → expand w s = expand w t ∧ large w s ≤ large w t ∧
      (Valid w s → Valid w t)) := by
  induction h with
  | refl => exact ⟨le_rfl,fun _ => ⟨rfl,le_rfl,id⟩⟩
  | tail u e ih =>
    have hh := high_mono hs u
    obtain ⟨l,g⟩ := ih (cap_down hh e.reach top)
    obtain ⟨k,f⟩ := good_step hw hh e top
    refine ⟨k.trans l,?_⟩
    intro p
    obtain ⟨A,B,C⟩ := g (by omega)
    obtain ⟨U,V,W⟩ := f (by omega)
    exact ⟨A.trans U,B.trans V,W ∘ C⟩

#print axioms chain
end Bundles

end
end FactorPoset.Filter
