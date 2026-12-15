import Spine

/-! Peel off a marked factor along a coarsening. -/
namespace FactorPoset.Filter
open Multiset
variable {x y z s t : Bag} {p a b n : ℕ}

lemma extend (h : up x y) (z : Bag) : up (x+z) (y+z) := by
  induction z using Multiset.induction_on with
  | empty => simpa using h
  | cons a z ih => simpa using stay ih a

lemma both (h : up x y) (g : up s t) : up (x+s) (y+t) :=
  (extend h s).trans (by simpa only [add_comm] using extend g y)

theorem peel (h : up (a ::ₘ x) y) :
    (∃ u, up x u ∧ y = a ::ₘ u) ∨
    ∃ b u, up x (b ::ₘ u) ∧ y = a*b ::ₘ u := by
  induction h with
  | refl => exact .inl ⟨x,.refl,rfl⟩
  | tail _ e ih =>
    rcases ih with ⟨u,hu,rfl⟩|⟨b,u,hu,rfl⟩
    · rcases first_cases e with ⟨b,v,rfl,rfl⟩|⟨v,hv,rfl⟩
      · exact .inr ⟨_,_,hu,rfl⟩
      · exact .inl ⟨_,hu.tail hv,rfl⟩
    · rcases first_cases e with ⟨c,v,rfl,rfl⟩|⟨v,hv,rfl⟩
      · exact .inr ⟨_,_,hu.tail (join b c v),by rw [mul_assoc]⟩
      · exact .inr ⟨_,_,hu.tail (hv.keep b),rfl⟩

def High (p : ℕ) (x : Bag) : Prop := ∀ a ∈ x, p < a
@[simp] theorem high_cons : High p (a ::ₘ x) ↔ p<a ∧ High p x := by
  simp [High]
@[simp] theorem high_add : High p (x+y) ↔ High p x ∧ High p y := by
  simp [High,or_imp,forall_and]
@[simp] theorem high_zero : High p 0 := by simp [High]
lemma high_mono (h : High p x) (he : up x y) : High p y := by
  induction he with
  | refl => exact h
  | tail _ e ih =>
    obtain ⟨a,b,u,rfl,rfl⟩ := e
    simp only [high_cons] at ih ⊢
    exact ⟨ih.1.trans_le (Nat.le_mul_of_pos_right a (by omega)), ih.2.2⟩

theorem cancel_common (ha : 0 < a) (hx : High 1 x) (h : up (a ::ₘ x) (a ::ₘ y)) : up x y := by
  rcases peel h with ⟨u,hu,e⟩|⟨b,u,hu,e⟩
  · rwa [(cons_inj_right _).mp e]
  rcases cons_eq_cons.mp e with ⟨he,rfl⟩|⟨_,w,rfl,rfl⟩
  · have hb := (high_cons.mp (high_mono hx hu)).1
    exact False.elim ((show a < a*b from by simpa using Nat.mul_lt_mul_of_pos_left hb ha).ne he)
  · rw [cons_swap b] at hu
    exact hu.tail (join _ _ _)
lemma remove_common (hx : High 1 x) (hz : High 1 z) (h : up (z+x) (z+y)) : up x y := by
  induction z using Multiset.induction_on with
  | empty => simpa using h
  | cons a z ih =>
    rw [cons_add,cons_add] at h
    rw [high_cons] at hz
    exact ih hz.2 (cancel_common (by omega) (high_add.mpr ⟨hz.2,hx⟩) h)

lemma high_down (h : High p x) (le : a ≤ p) : High a x :=
  fun i hi => le.trans_lt (h i hi)
lemma high_rep (hp : 1 < p) (n : ℕ) : High 1 (replicate n p) := by
  intro a ha
  rw [(mem_replicate.mp ha).2]
  exact hp

lemma lower (h : High p x) (hp : 1 < p) (he : up (x + replicate n p) (a ::ₘ y)) :
    p ≤ a := by
  have h1 : High (p-1) (x+replicate n p) := by
    rw [high_add]; refine ⟨high_down h (by omega),?_⟩
    intro b hb
    rw [(mem_replicate.mp hb).2]; omega
  have := (high_cons.mp (high_mono h1 he)).1
  omega

def scale (p : ℕ) (x : Bag) : Bag := x.map (·*p)
@[simp] lemma scale_cons : scale p (a ::ₘ x) = a*p ::ₘ scale p x := by simp [scale]
@[simp] lemma scale_zero : scale p 0 = 0 := by simp [scale]
@[simp] lemma scale_add : scale p (x+y) = scale p x + scale p y := by simp [scale]
@[simp] lemma scale_card : card (scale p x) = card x := by simp [scale]
lemma scale_high (hp : 1 < p) (h : High p x) : High p (scale p x) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  exact bigger (hp.trans (h _ hb)) hp

lemma dilute (hx : High p x) (he : up x (p ::ₘ y)) : False :=
  (lt_irrefl p) (high_cons.mp (high_mono hx he)).1

lemma raise_all (p : ℕ) (x : Bag) : up (x + replicate (card x) p) (scale p x) := by
  induction x using Multiset.induction_on with
  | empty => simp; exact .refl
  | cons a x ih =>
    rw [card_cons,replicate_succ,cons_add,add_cons,scale_cons]
    exact (join _ _ _).reach.trans (stay ih _)

#print axioms peel
#print axioms remove_common
end FactorPoset.Filter
