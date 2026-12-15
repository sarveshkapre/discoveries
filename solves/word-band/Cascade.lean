import Alternating
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


lemma edge_step {g : Bag → ℤ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (hx : High 1 x)
    (he : x.prod = volume p q i j L) (hl : 1<L) (nl : L≠q)
    (hg : Inverts q p (j+1) i x g) :
    let f := fun z => point (folded p q i j L) z - point (opened p q i j L) z - g z
    Inverts p q i j x f ∧ (f x ≠ 0 ↔
      (x = folded p q i j L ∨ x = opened p q i j L) ∨ g x ≠ 0) := by
  dsimp only
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z hz
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hg.1 z hz,
      ←edges_sum hp hq ne (high_mono hx hz) ((up_prod hz).symm.trans he) hl]
    ring
  all_goals
    have sf : card (folded p q i j L) = i+j+2 := by simp [folded,blocks];omega
    have so : card (opened p q i j L) = i+j+3 := by simp [opened,blocks];omega
    have cf : count q (folded p q i j L) = j := by
      rw [folded,(block_counts ne).2,count_cons_of_ne (bigger hp.one_lt hq.one_lt).ne,
        count_cons_of_ne nl.symm,count_zero,add_zero]
    have co : i < count p (opened p q i j L) := by
      rw [opened,(block_counts ne).1,count_cons_self];omega
    have n : folded p q i j L ≠ opened p q i j L := ne_card (by omega)
    have zero1 (m : x = folded p q i j L) : g x = 0 := by
      by_contra v
      have := (hg.2 v).2.1
      rw [m] at this
      omega
    have zero2 (m : x = opened p q i j L) : g x = 0 := by
      by_contra v
      have := (hg.2 v).2.2 (by rw [m];omega)
      rw [m] at this
      omega
  · simp only [point]
    by_cases m : x = folded p q i j L
    · rw [zero1 m,m,if_pos rfl,if_neg n,sf,cf,show i+j+2+(i+j) = 2*(i+j+1) by omega,pow_mul]
      norm_num
    by_cases b : x = opened p q i j L
    · rw [zero2 b,b,if_neg n.symm,if_pos rfl,so,show i+j+3+(i+j) = 2*(i+j+1)+1 by omega,
        pow_succ,pow_mul]
      norm_num
    rw [if_neg m,if_neg b,sub_zero,zero_sub]
    intro h
    obtain ⟨e,d,_⟩ := hg.2 (neg_ne_zero.mp h)
    rw [e,show card x + (j+1+i) = card x+(i+j)+1 by omega,pow_succ]
    exact ⟨by ring,by omega,by omega⟩
  · by_cases m : x = folded p q i j L
    · rw [zero1 m,m];simp [point,n]
    by_cases b : x = opened p q i j L
    · rw [zero2 b,b];simp [point,n.symm]
    simp [point,m,b]

theorem invert_edge (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (hx : High 1 x)
    (he : x.prod = volume p q i j L) (hl : 1<L) :
    ∃ g, Inverts p q i j x g ∧ (g x ≠ 0 ↔ Tracks x p q i j L) := by
  induction L using Nat.strong_induction_on generalizing p q i j with
  | h L ih =>
    by_cases nl : L=q
    · subst L
      obtain ⟨g,s⟩ := edge_last hp hq ne hx he
      exact ⟨_,g,by simp [s]⟩
    suffices step : ∃ g, Inverts q p (j+1) i x g ∧
        (g x ≠ 0 ↔ ∃ a, L=q*a ∧ 1<a ∧ Tracks x q p (j+1) i a) by
      obtain ⟨g,hg,hs⟩ := step
      obtain ⟨h,e⟩ := edge_step hp hq ne hx he hl nl hg
      exact ⟨_,h,by rw [e,hs,tracks_iff hl nl]⟩
    by_cases dv : q ∣ L
    · obtain ⟨a,rfl⟩ := dv
      have ha : 1<a := by
        by_contra! u
        interval_cases a
        · simp at hl
        · simp at nl
      have he' : x.prod = volume q p (j+1) i a := by rw [he,volume,volume,pow_succ];ring
      obtain ⟨g,hg,hs⟩ := ih a (bigger hq.one_lt ha) hq hp ne.symm he' ha
      refine ⟨g,hg,hs.trans ⟨fun h => ⟨_,rfl,ha,h⟩,?_⟩⟩
      rintro ⟨b,h,_,hb⟩
      rwa [Nat.eq_of_mul_eq_mul_left hq.pos h]
    refine ⟨_,edge_end hp hq ne he dv,⟨fun h => (h rfl).elim,?_⟩⟩
    rintro ⟨a,h,_⟩
    exact (dv ⟨a,h⟩).elim

#print axioms invert_edge
end
end FactorPoset.Filter
