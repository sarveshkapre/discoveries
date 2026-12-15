import Moves

/-! After removing the cone where two copies of p merge, at most six
states can remain if only two other factors are present. -/
namespace FactorPoset.Filter
open Multiset
variable {p a b n : ℕ} {y : Bag}

lemma track {s : Bag} (P : Bag → Prop) (h : up s y) (start : P s)
    (go : ∀ v w, P v → step v w → P w) : P y := by
  induction h with
  | refl => exact start
  | tail _ e ih => exact go _ _ ih e

lemma left_bad (p a b n : ℕ) :
    step (p*p ::ₘ two p a b n) (two p (a*p*p) b n) := by
  change step (p*p ::ₘ a ::ₘ _) ((a*p*p) ::ₘ _)
  rw [cons_swap (p*p) a, mul_assoc a]
  exact join _ _ _

lemma right_bad (p a b n : ℕ) :
    step (p*p ::ₘ two p a b n) (two p a (b*p*p) n) := by
  unfold two one
  rw [cons_swap (p*p) a,cons_swap (p*p) b,mul_assoc b]
  exact (join _ _ _).keep _

lemma one_rem (h : up (one p a (n+2)) y) :
    y = one p a (n+2) ∨ y = one p (a*p) (n+1) ∨ up (p*p ::ₘ one p a n) y := by
  apply track (fun v => v = one p a (n+2) ∨ v = one p (a*p) (n+1) ∨ up (p*p ::ₘ one p a n) v)
    h (.inl rfl)
  rintro v w (rfl|rfl|hv) e
  · rcases one_cases e with ⟨m,he,rfl⟩ | ⟨m,he,rfl⟩
    · exact .inr (.inl (by rw [show m=n+1 by omega]))
    · exact .inr (.inr (by rw [show m=n by omega]))
  · right; right
    rcases one_cases e with ⟨m,he,rfl⟩ | ⟨m,he,rfl⟩
    · rw [show m=n by omega,mul_assoc a,show p*p ::ₘ one p a n = a ::ₘ p*p ::ₘ replicate n p from cons_swap _ _ _]
      exact (join _ _ _).reach
    · rw [show n=m+1 by omega]
      exact ((one_inc p a m).keep _).reach
  · exact .inr (.inr (hv.tail e))

abbrev bad (p a b n : ℕ) := p*p ::ₘ two p a b n

def Survives (p a b n : ℕ) (y : Bag) : Prop :=
  y = two p a b (n+2) ∨ y = two p (a*p) b (n+1) ∨ y = two p a (b*p) (n+1) ∨
  y = two p (a*p) (b*p) n ∨ y = one p (a*b) (n+2) ∨ y = one p (a*b*p) (n+1) ∨
  up (bad p a b n) y

lemma two_rem (h : up (two p a b (n+2)) y) : Survives p a b n y := by
  apply track (Survives p a b n) h (.inl rfl)
  rintro v w (rfl|rfl|rfl|rfl|rfl|rfl|hv) e
  · rcases two_cases e with rfl|⟨m,d,rfl⟩|⟨m,d,rfl⟩|⟨m,d,rfl⟩
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · rw [show m=n+1 by omega]
      exact .inr (.inl rfl)
    · rw [show m=n+1 by omega]
      exact .inr (.inr (.inl rfl))
    · rw [show m=n by omega]
      exact .inr (.inr (.inr (.inr (.inr (.inr .refl)))))
  · unfold Survives
    rcases two_cases e with rfl|⟨m,d,rfl⟩|⟨m,d,rfl⟩|⟨m,d,rfl⟩
    · simp [show a*p*b = a*b*p by ring]
    · rw [show m=n by omega]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (left_bad _ _ _ _).reach)))))
    · simp [show m=n by omega]
    · rw [show n=m+1 by omega]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((two_left p a b m).keep _).reach)))))
  · unfold Survives
    rcases two_cases e with rfl|⟨m,d,rfl⟩|⟨m,d,rfl⟩|⟨m,d,rfl⟩
    · simp [←mul_assoc]
    · simp [show m=n by omega]
    · rw [show m=n by omega]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (right_bad _ _ _ _).reach)))))
    · rw [show n=m+1 by omega]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((two_right p a b m).keep _).reach)))))
  · unfold Survives
    iterate 6 right
    rcases two_cases e with rfl|⟨m,d,rfl⟩|⟨m,d,rfl⟩|⟨m,d,rfl⟩
    · rw [show a*p*(b*p)=a*p*p*b by ring]
      exact (left_bad p a b n).reach.tail (together _ _ _ _)
    · subst n
      exact (left_bad p a b _).reach.tail (two_right _ _ _ _)
    · subst n
      exact (right_bad p a b _).reach.tail (two_left _ _ _ _)
    · subst n
      exact ((two_left p a b (m+1)).keep _).reach.tail ((two_right p (a*p) b m).keep _)
  · unfold Survives
    iterate 4 right
    rcases one_rem e.reach with he|he|he
    · exact .inl he
    · exact .inr (.inl he)
    · exact .inr (.inr (((together p a b n).keep _).reach.trans he))
  · unfold Survives
    iterate 4 right
    rcases one_rem ((one_inc p (a*b) (n+1)).reach.tail e) with he|he|he
    · exact .inl he
    · exact .inr (.inl he)
    · exact .inr (.inr (((together p a b n).keep _).reach.trans he))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (hv.tail e))))))

end FactorPoset.Filter
