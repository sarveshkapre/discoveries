import Invert

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

def Shape (p i L : ℕ) (x : Bag) : Prop :=
  x = mixed p i L ∨ x = plain p (i+2) L

def Occurs (p i L : ℕ) (x : Bag) : Prop :=
  ∃ k r : ℕ, L = p^k*r ∧ 1<r ∧ r≠p ∧ Shape p (i+k) r x

lemma no_terminal (hp : p.Prime) : ¬ Occurs p i p x := by
  rintro ⟨k,r,h,hr,ne,_⟩
  exact ne (((Nat.dvd_prime hp).mp ⟨p^k,by rw [mul_comm];exact h⟩).resolve_left hr.ne')

lemma shape_split (hl : 1<L) (ne : L≠p) :
    Occurs p i L x ↔ Shape p i L x ∨ ∃ a, L=p*a ∧ Occurs p (i+1) a x := by
  constructor
  · rintro ⟨k,r,h,hr,hne,hs⟩
    cases k with
    | zero => simp only [pow_zero,one_mul] at h;subst L;exact .inl hs
    | succ k =>
      rw [pow_succ',mul_assoc] at h
      exact .inr ⟨_,h,k,r,rfl,hr,hne,by rw [show i+1+k=i+k.succ by omega];exact hs⟩
  · rintro (hs|⟨a,h,k,r,he,hr,hne,hs⟩)
    · exact ⟨0,L,by simp,hl,ne,hs⟩
    · exact ⟨k+1,r,by rw [h,he,pow_succ',mul_assoc],hr,hne,
        by rw [show i+(k+1)=i+1+k by omega];exact hs⟩

lemma support_step {g : Bag → ℤ} (ne : L≠p) (hg : Resolves p (i+1) x g) :
    point (mixed p i L) x - point (plain p (i+2) L) x - g x ≠ 0 ↔
      Shape p i L x ∨ g x ≠ 0 := by
  have sz : card (mixed p i L) = i+2 := by simp [mixed]
  have sp : card (plain p (i+2) L) = i+3 := by simp [plain]
  have pc : count p (plain p (i+2) L) = i+2 := by
    simp only [plain,count_add,count_replicate_self,count_cons_of_ne ne.symm,count_zero,add_zero]
  by_cases m : x = mixed p i L
  · subst x
    have n : mixed p i L ≠ plain p (i+2) L := ne_card (by omega)
    have zero : g (mixed p i L) = 0 := by
      by_contra v
      have := (hg.2 v).2.1
      omega
    simp [Shape,point,zero,n]
  by_cases b : x = plain p (i+2) L
  · subst x
    have zero : g (plain p (i+2) L) = 0 := by
      by_contra v
      have := (hg.2 v).2.2 (by omega)
      omega
    simp [Shape,point,zero,m]
  simp [Shape,point,m,b]

theorem precise (hp : p.Prime) (hx : High 1 x) (he : x.prod = p^(i+2)*L)
    (hl : 1<L) : ∃ g, Resolves p i x g ∧ (g x ≠ 0 ↔ Occurs p i L x) := by
  induction L using Nat.strong_induction_on generalizing i with
  | h L ih =>
    by_cases e : L=p
    · subst L
      exact ⟨_,terminal hp hx he,by simp [no_terminal hp]⟩
    suffices next : ∃ g, Resolves p (i+1) x g ∧
        (g x ≠ 0 ↔ ∃ a, L=p*a ∧ Occurs p (i+1) a x) by
      obtain ⟨g,hg,hs⟩ := next
      exact ⟨_,invert_step hp hx he hl e hg,by rw [support_step e hg,hs,shape_split hl e]⟩
    by_cases dv : p ∣ L
    · obtain ⟨a,rfl⟩ := dv
      have ha : 1<a := by
        by_contra! u
        interval_cases a
        · simp at hl
        · simp at e
      have he' : x.prod = p^(i+1+2)*a := by
        rw [he,show i+1+2=i+2+1 by omega,pow_succ p (i+2),mul_assoc]
      obtain ⟨g,hg,hs⟩ := ih a (bigger hp.one_lt ha) he' ha
      refine ⟨g,hg,hs.trans ⟨fun h => ⟨_,rfl,h⟩,?_⟩⟩
      rintro ⟨b,h,hb⟩
      rwa [Nat.eq_of_mul_eq_mul_left hp.pos h]
    refine ⟨_,bottom hp he dv,⟨fun h => (h rfl).elim,?_⟩⟩
    rintro ⟨a,h,_⟩
    exact (dv ⟨a,h⟩).elim

#print axioms precise
end
end FactorPoset.Filter
