import Peel

/-! Two entries which every block divisible by w must contain. -/
namespace FactorPoset.Filter
open Multiset
variable {x y z r s : Bag} {w a b c : ℕ}

def Guard (w : ℕ) (a b : ℕ) (r : Bag) : Prop :=
  (¬ w ∣ a*r.prod) ∧ (¬ w ∣ b*r.prod)

def PairCore (w : ℕ) (x : Bag) : Prop :=
  ∃ a b r, x = a ::ₘ b ::ₘ r ∧ Guard w a b r

def Free (w : ℕ) (x : Bag) : Prop := ∀ v ∈ x, ¬ w ∣ v

lemma step.prod_eq (h : step x y) : x.prod = y.prod := by
  obtain ⟨a,b,r,rfl,rfl⟩ := h
  simp [mul_assoc]

lemma up_prod (h : up x y) : x.prod = y.prod := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans e.prod_eq

lemma free_of_prod (h : ¬ w ∣ x.prod) : Free w x :=
  fun _ hi hd => h (hd.trans (dvd_prod hi))

lemma PairCore.free (h : PairCore w x) : Free w x := by
  obtain ⟨a,b,r,rfl,h⟩ := h
  intro v hv
  rcases mem_cons.mp hv with rfl | hv
  · exact fun hd => h.1 (hd.trans (dvd_mul_right _ _))
  · exact fun hd => h.2 (hd.trans (by rw [← prod_cons]; exact dvd_prod hv))

lemma Guard.shift (h : Guard w a b (c ::ₘ r)) : Guard w (a*c) b r := by
  simp only [Guard,prod_cons] at h
  refine ⟨by rw [mul_assoc]; exact h.1,?_⟩
  intro he
  exact h.2 (by rw [mul_left_comm]; exact dvd_mul_of_dvd_right he _)

lemma Guard.swap (h : Guard w a b r) : Guard w b a r := ⟨h.2,h.1⟩

lemma guard_step (h : Guard w a b r) (e : step (a ::ₘ b ::ₘ r) y)
    (hn : ¬ up (a*b ::ₘ r) y) :
    ∃ i j t, y = i ::ₘ j ::ₘ t ∧ Guard w i j t ∧ up (a*b ::ₘ r) (i*j ::ₘ t) := by
  rcases first_cases e with ⟨c,u,g,rfl⟩ | ⟨u,hu,rfl⟩
  · rcases cons_eq_cons.mp g with ⟨rfl,rfl⟩ | ⟨_,t,rfl,rfl⟩
    · exact (hn .refl).elim
    · refine ⟨_,_,_,rfl,h.shift,?_⟩
      rw [mul_right_comm a _ b]
      exact (join _ _ _).reach
  · rcases first_cases hu with ⟨c,t,rfl,rfl⟩ | ⟨t,ht,rfl⟩
    · refine ⟨_,_,_,rfl,h.swap.shift.swap,?_⟩
      rw [← mul_assoc]
      exact (join _ _ _).reach
    · exact ⟨_,_,_,rfl,by rwa [Guard,←ht.prod_eq], (ht.keep _).reach⟩

lemma guard_up (h : Guard w a b r) (e : up (a ::ₘ b ::ₘ r) y)
    (hn : ¬ up (a*b ::ₘ r) y) : PairCore w y := by
  generalize he : a ::ₘ b ::ₘ r = x at e
  induction e using Relation.ReflTransGen.head_induction_on generalizing a b r with
  | refl => exact ⟨_,_,_,he.symm,h⟩
  | head e g ih =>
    rw [← he] at e
    obtain ⟨i,j,t,rfl,hij,u⟩ := guard_step h e (fun he => hn (he.trans g))
    exact ih hij (fun he => hn (u.trans he)) rfl

def Good (w : ℕ) (x : Bag) : Prop := (¬ w ∣ x.prod) ∨ PairCore w x

lemma good_after {v : ℕ} (h : Good w (v ::ₘ x)) : Good (w*v) x := by
  have lead : w ∣ w*v := dvd_mul_right w v
  rcases h with e | ⟨a,b,r,he,g⟩
  · exact .inl fun t => e ((lead.trans t).trans (by rw [prod_cons]; exact dvd_mul_left _ _))
  rcases cons_eq_cons.mp he with ⟨rfl,rfl⟩ | ⟨_,u,rfl,hu⟩
  · exact .inl fun t => g.2 (by rw [← prod_cons]; exact lead.trans t)
  rcases cons_eq_cons.mp hu with ⟨rfl,rfl⟩ | ⟨_,t,rfl,rfl⟩
  · exact .inl fun d => g.1 (by rw [← prod_cons]; exact lead.trans d)
  · exact .inr ⟨_,_,_,rfl,fun d => g.swap.shift.2 (lead.trans d),fun d => g.shift.2 (lead.trans d)⟩

#print axioms guard_up
#print axioms good_after
end FactorPoset.Filter
