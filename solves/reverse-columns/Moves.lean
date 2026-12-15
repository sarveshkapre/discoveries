import Cone

namespace FactorPoset.Filter
open Multiset
variable {a b p m : ℕ} {s t : Bag}

abbrev one (p a m : ℕ) := a ::ₘ replicate m p
abbrev two (p a b m : ℕ) := a ::ₘ one p b m

lemma first_cases (h : step (a ::ₘ s) t) :
    (∃ b u, s = b ::ₘ u ∧ t = a*b ::ₘ u) ∨ ∃ u, step s u ∧ t = a ::ₘ u := by
  obtain ⟨b,c,u,h,rfl⟩ := h
  rcases cons_eq_cons.mp h with ⟨rfl,rfl⟩ | ⟨_,v,rfl,e⟩
  · exact .inl ⟨_,_,rfl,rfl⟩
  rcases cons_eq_cons.mp e with ⟨rfl,rfl⟩ | ⟨_,w,rfl,rfl⟩
  · exact .inl ⟨_,_,rfl,by rw [mul_comm]⟩
  · exact .inr ⟨_,join b c w,cons_swap _ _ _⟩

lemma rep_out (h : replicate m p = a ::ₘ s) :
    ∃ n, m = n+1 ∧ a = p ∧ s = replicate n p := by
  have ha : a ∈ replicate m p := by rw [h]; simp
  obtain ⟨_,rfl⟩ := mem_replicate.mp ha
  cases m with
  | zero => simp at h
  | succ n => exact ⟨n,rfl,rfl,by rw [replicate_succ,cons_inj_right] at h; exact h.symm⟩

lemma rep_step (h : step (replicate m p) t) :
    ∃ n, m = n+2 ∧ t = p*p ::ₘ replicate n p := by
  obtain ⟨a,b,u,e,rfl⟩ := h
  obtain ⟨n,rfl,rfl,he⟩ := rep_out e
  obtain ⟨k,rfl,rfl,rfl⟩ := rep_out he.symm
  exact ⟨_,rfl,rfl⟩

lemma one_cases (h : step (one p a m) t) :
    (∃ n, m = n+1 ∧ t = one p (a*p) n) ∨
    (∃ n, m = n+2 ∧ t = p*p ::ₘ one p a n) := by
  rcases first_cases h with ⟨b,u,e,rfl⟩ | ⟨u,e,rfl⟩
  · obtain ⟨n,rfl,rfl,rfl⟩ := rep_out e
    exact .inl ⟨_,rfl,rfl⟩
  · obtain ⟨n,rfl,rfl⟩ := rep_step e
    exact .inr ⟨_,rfl,cons_swap _ _ _⟩

lemma two_cases (h : step (two p a b m) t) :
    t = one p (a*b) m ∨ (∃ n, m = n+1 ∧ t = two p (a*p) b n) ∨
    (∃ n, m = n+1 ∧ t = two p a (b*p) n) ∨
    (∃ n, m = n+2 ∧ t = p*p ::ₘ two p a b n) := by
  rcases first_cases h with ⟨c,u,e,rfl⟩ | ⟨u,e,rfl⟩
  · rcases cons_eq_cons.mp e with ⟨rfl,rfl⟩ | ⟨_,v,hv,rfl⟩
    · exact .inl rfl
    obtain ⟨n,rfl,rfl,rfl⟩ := rep_out hv
    exact .inr (.inl ⟨_,rfl,rfl⟩)
  · rcases one_cases e with ⟨n,rfl,rfl⟩ | ⟨n,rfl,rfl⟩
    · exact .inr (.inr (.inl ⟨_,rfl,rfl⟩))
    · exact .inr (.inr (.inr ⟨_,rfl,cons_swap _ _ _⟩))

lemma step.keep (e : step s t) (c : ℕ) : step (c ::ₘ s) (c ::ₘ t) := by
  obtain ⟨a,b,u,rfl,rfl⟩ := e
  exact ⟨a,b,c ::ₘ u,by rw [cons_swap c,cons_swap c b],cons_swap _ _ _⟩

lemma step.reach (e : step s t) : up s t := .single e

lemma stay (e : up s t) (c : ℕ) : up (c ::ₘ s) (c ::ₘ t) := by
  induction e with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.keep c)

lemma one_inc (p a n : ℕ) : step (one p a (n+1)) (one p (a*p) n) := by
  unfold one
  rw [replicate_succ]
  exact join _ _ _

lemma two_left (p a b n : ℕ) : step (two p a b (n+1)) (two p (a*p) b n) := by
  unfold two one
  rw [cons_swap a b,cons_swap (a*p) b]
  exact (one_inc _ _ _).keep _

lemma two_right (p a b n : ℕ) : step (two p a b (n+1)) (two p a (b*p) n) :=
  (one_inc _ _ _).keep _

lemma together (p a b n : ℕ) : step (two p a b n) (one p (a*b) n) := join _ _ _

lemma duplicate (p n : ℕ) : step (replicate (n+2) p) (p*p ::ₘ replicate n p) := by
  rw [replicate_succ,replicate_succ]
  exact join _ _ _

lemma one_bad (p a n : ℕ) : step (one p a (n+2)) (p*p ::ₘ one p a n) := by
  rw [cons_swap]
  exact (duplicate _ _).keep _

lemma two_bad (p a b n : ℕ) : step (two p a b (n+2)) (p*p ::ₘ two p a b n) := by
  rw [cons_swap]
  exact (one_bad _ _ _).keep _

lemma up_card (h : up s t) : card t ≤ card s := by
  simpa using coarsens_length_le (to_up h)

lemma up_same (h : up s t) (e : card s ≤ card t) : s = t := by
  have g := to_up h
  have hl : line t = line s := by
    by_contra hh
    have := coarsens_length_lt g hh
    simp only [len_line] at this
    omega
  simpa using congrArg (fun w : State => (w : Bag)) hl.symm

lemma up_adj (h : up s t) (e : card s = card t + 1) : step s t := by
  rcases h.cases_head with rfl | ⟨z,hz,ht⟩
  · omega
  · have eq : card z ≤ card t := by
      obtain ⟨a,b,u,rfl,rfl⟩ := hz
      simp only [card_cons] at e ⊢
      omega
    rwa [← up_same ht eq]

end FactorPoset.Filter
