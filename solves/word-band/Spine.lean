import Remainder

namespace FactorPoset.Filter
open Multiset
variable {p a b n : ℕ} {s t : Bag}

lemma bigger (ha : 1 < a) (hp : 1 < p) : p < a*p := by
  simpa using (Nat.mul_lt_mul_of_pos_right ha (show 0 < p by omega))

lemma grow (ha : 1 < a) (hp : 1 < p) : a < a*p := by
  rw [mul_comm]; exact bigger hp ha

lemma ne_card (h : card s ≠ card t) : s ≠ t := fun e => h (congrArg card e)

lemma ne_count (p : ℕ) (h : count p s ≠ count p t) : s ≠ t :=
  fun e => h (congrArg (count p) e)

theorem singleton_value (a : ℕ) : value (a ::ₘ 0) = 1 := by
  simp [value,mobiusTop,mobiusFuel]

theorem pair_value (a b : ℕ) : value (a ::ₘ b ::ₘ 0) = -1 := by
  have ce : cone (a ::ₘ b ::ₘ 0) = {a ::ₘ b ::ₘ 0, a*b ::ₘ 0} := by
    ext y
    rw [mem_cone,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      rcases h.cases_head with he|⟨z,e,hz⟩
      · exact Or.inl he.symm
      · change step (two 2 a b 0) z at e
        rcases two_cases e with rfl|⟨m,d,_⟩|⟨m,d,_⟩|⟨m,d,_⟩ <;> try omega
        rcases hz.cases_head with rfl|⟨t,ht,_⟩
        · exact Or.inr rfl
        · rcases one_cases ht with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
    · rintro (rfl|rfl)
      · exact .refl
      · exact (join _ _ _).reach
  have h := cone_zero (x:=a ::ₘ b ::ₘ 0) (by simp)
  have hn : a ::ₘ b ::ₘ (0:Bag) ≠ a*b ::ₘ 0 := ne_card (by simp)
  rw [ce,Finset.sum_insert (by simpa using hn),Finset.sum_singleton,singleton_value] at h
  omega

lemma one_step (hp : 1 < p) (ha : 1 < a) (hn : p ≠ a) (n : ℕ) :
    value (one p a (n+2)) = -value (one p (a*p) (n+1)) := by
  let s := one p a (n+2)
  let u := one p (a*p) (n+1)
  let t := p*p ::ₘ one p a n
  have h1 : ¬up t s := by
    intro h
    have := up_card h
    simp [t,s,one] at this
  have h2 : ¬up t u := by
    intro h
    have e := up_same h (by simp [u,t,one])
    apply ne_count p _ e
    simp [u,t,one,hn,(bigger ha hp).ne,(bigger hp hp).ne]
  have ce : cone s \ cone t = {s,u} := by
    ext y
    simp only [Finset.mem_sdiff,mem_cone,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hy,hny⟩
      exact (one_rem hy).imp_right (fun h => h.resolve_right hny)
    · rintro (rfl|rfl)
      · exact ⟨.refl,h1⟩
      · exact ⟨(one_inc _ _ _).reach,h2⟩
  have h := difference_zero (x:=s) (y:=t) (one_bad _ _ _).reach
    (by simp [s,one]) (by simp [t,one])
  have hn' : s ≠ u := ne_card (by simp [s,u,one])
  rw [ce,Finset.sum_insert (by simpa using hn'),Finset.sum_singleton] at h
  exact eq_neg_of_add_eq_zero_left h

theorem one_value (hp : 1 < p) (ha : 1 < a) (hn : p ≠ a) (n : ℕ) :
    value (one p a n) = (-1:ℤ)^n := by
  induction n generalizing a with
  | zero => exact singleton_value a
  | succ n ih =>
    cases n with
    | zero => simpa [one] using pair_value a p
    | succ n =>
      rw [one_step hp ha hn,ih (hp.trans (bigger ha hp)) (bigger ha hp).ne,pow_succ]
      ring

#print axioms one_value
end FactorPoset.Filter
