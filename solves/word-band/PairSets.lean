import Transfer

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

def splits (w : ℕ) (r : Bag) (t : Bag) :=
  ∃ a b s, r = a ::ₘ b ::ₘ s ∧ t = w*a ::ₘ w*b ::ₘ s

lemma entries (hr : High 1 r) (hd : Squarefree r.prod)
    (hc : Covered w r.prod) (hn : w ∉ r) : Free w r := by
  intro v hv hvw
  obtain ⟨s,rfl⟩ := exists_cons_of_mem hv
  obtain ⟨c,rfl⟩ := hvw
  rw [prod_cons,mul_assoc] at hd hc
  have ha := (high_cons.mp hr).1
  have gt : 1 < c := by
    by_contra! le
    interval_cases c
    · simp at ha
    · exact hn (by simp)
  obtain ⟨p,hp,pc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  have dp := pc.trans (dvd_mul_right c s.prod)
  have pw := hc p hp (dp.trans (dvd_mul_left _ w))
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (Nat.coprime_of_squarefree_mul hd) pw dp)

lemma sf_nodup (hr : High 1 r) (hd : Squarefree r.prod) : r.Nodup := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [high_cons] at hr
    rw [prod_cons] at hd
    rw [nodup_cons]
    exact ⟨fun hm => (ne_of_gt hr.1) ((Nat.coprime_of_squarefree_mul hd).eq_one_of_dvd (dvd_prod hm)),
      ih hr.2 (hd.squarefree_of_dvd (dvd_mul_left _ _))⟩

lemma free_tail (h : Free w (a ::ₘ r)) : Free w r :=
  fun _ m => h _ (mem_cons_of_mem m)

lemma see_pair (hw : 1 < w) (hf : Free w r) (e : w*c ∈ w*a ::ₘ w*b ::ₘ r) :
    c = a ∨ c = b := by
  rcases mem_cons.mp e with he | he
  · exact .inl (Nat.eq_of_mul_eq_mul_left (by omega) he)
  rcases mem_cons.mp he with he | he
  · exact .inr (Nat.eq_of_mul_eq_mul_left (by omega) he)
  exact (hf _ he (dvd_mul_right _ _)).elim

lemma read_pair (hw : 1 < w) (hf : Free w r) :
    splits w s (w*a ::ₘ w*b ::ₘ r) ↔ s = a ::ₘ b ::ₘ r := by
  refine ⟨?_,fun e => ⟨_,_,_,e,rfl⟩⟩
  rintro ⟨i,j,v,rfl,he⟩
  rcases cons_eq_cons.mp he with ⟨hi,hj0⟩|⟨_,g,gg,hj0⟩
  · rw [Nat.eq_of_mul_eq_mul_left (show 0<w by omega) hi]
    rcases cons_eq_cons.mp hj0 with
      ⟨hj,rfl⟩ | ⟨_,y,rfl,_⟩
    · rw [Nat.eq_of_mul_eq_mul_left (show 0<w by omega) hj]
    · exact (hf _ (mem_cons_self _ _) (dvd_mul_right _ _)).elim
  · rcases cons_eq_cons.mp gg with ⟨hi,rfl⟩|⟨_,y,rfl,_⟩
    · rcases cons_eq_cons.mp hj0 with
        ⟨hj,rfl⟩ | ⟨_,y,_,rfl⟩
      · rw [Nat.eq_of_mul_eq_mul_left (show 0<w by omega) hi,
          Nat.eq_of_mul_eq_mul_left (show 0<w by omega) hj,cons_swap]
      · exact (hf _ (mem_cons_self _ _) (dvd_mul_right _ _)).elim
    · exact (hf _ (mem_cons_self _ _) (dvd_mul_right _ _)).elim

lemma single_no (hf : Free w r) :
    ¬ splits w s (w*a ::ₘ r) := by
  rintro ⟨i,j,v,_,he⟩
  rcases cons_eq_cons.mp he with ⟨_,rfl⟩|⟨_,g,rfl,_⟩
  · exact hf _ (mem_cons_self _ _) (dvd_mul_right _ _)
  · exact hf _ (mem_cons_self _ _) (dvd_mul_right _ _)

lemma split_absent (hw : 1 < w) (hr : High 1 r) (hn : w ∉ r) (h : splits w r t) :
    w ∉ t := by
  obtain ⟨a,b,s,rfl,rfl⟩ := h
  simp only [high_cons] at hr
  simp only [mem_cons,not_or] at hn ⊢
  exact ⟨(grow hw hr.1).ne,(grow hw hr.2.1).ne,hn.2.2⟩

lemma split_up (h : splits w r t) : up (w ::ₘ w ::ₘ r) t := by
  obtain ⟨a,b,s,rfl,rfl⟩ := h
  rw [cons_swap w a]
  exact (join w a _).reach.tail ((join w b _).keep _)
end
end FactorPoset.Filter
