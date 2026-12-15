import Combined
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


theorem cross_rows {g : Bag → ℤ} (hw : 1<w) (hx : High 1 x) (hn : 0<card x) (h : w ∉ x)
    (he : x.prod = w*(p^2*q)) (hp : p.Prime) (hq : q.Prime) (neq : p≠q) (hg : Inverts p q 1 0 x g) :
    value (w ::ₘ x) + (∑ a ∈ x.toFinset, value (plug w x a)) =
      -(point (central p q w) x + g x) := by
  let D := insert (rival p q w) (cone (w ::ₘ x))
  let c (t : Bag) := point (rival p q w) t * (point (central p q w) x + g x)
  rw [←score_distinct hw hx h]
  have sub : cone (w ::ₘ x) ⊆ D := Finset.subset_insert ..
  have e : ∑ t ∈ D, c t * value t = -(point (central p q w) x + g x) := by
    rw [Finset.sum_eq_single_of_mem (rival p q w) (Finset.mem_insert_self ..)]
    · have v : value (rival p q w) = -1 := pair_value _ _
      rw [v];simp [c,point]
    · intro t _ ne; simp [c,point,ne]
  refine (signed_rows (c:=c) hx hn sub ?_).trans e
  intro t ht
  by_cases ne : t = rival p q w
  · subst t
    have ct : c (rival p q w) = point (central p q w) x + g x := by simp [c,point]
    rw [ct]
    exact correction hw hx he hp hq neq hg
  have hu := mem_cone.mp ((Finset.mem_insert.mp ht).resolve_left ne)
  obtain ⟨f,hh,ev⟩ := regular hw hx h hp hq neq he ne hu
  exact ⟨f,hh,by rw [ev];simp [c,point,ne]⟩


theorem cross_cancel {g : Bag → ℤ} (hw : 1<w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*(p^2*q)) (hp : p.Prime) (hq : q.Prime) (neq : p≠q) (hg : Inverts p q 1 0 x g) :
    value (w ::ₘ x) = (-1:ℤ)^card x * (x.countPerms:ℤ) - g x := by
  have hn : 0 < card x := by
    apply card_pos.mpr
    intro h0
    rw [h0,prod_zero] at he
    have := hw.trans (grow hw ((one_lt_pow₀ hp.one_lt (by decide : 2≠0)).trans
      (grow (one_lt_pow₀ hp.one_lt (by decide : 2≠0)) hq.one_lt)))
    omega
  have term : ∀ a ∈ x.toFinset, value (plug w x a) =
      (-1:ℤ)^(card x-1)*((x.erase a).countPerms:ℤ) -
        (if a=p then point (central p q w) x else 0) := by
    intro a ha
    obtain ⟨r,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp ha)
    rw [plug,erase_cons_head,card_cons,Nat.add_sub_cancel]
    exact cross_term hw (high_cons.mp hx).1 (high_cons.mp hx).2 hp hq he
  have cnt : (∑ a ∈ x.toFinset, if a=p then point (central p q w) x else 0) =
      point (central p q w) x := by
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · rename_i no
      have ne : x ≠ central p q w := fun e => no (by simp [e,central])
      rw [point,if_neg ne]
  have row := cross_rows hw hx hn h he hp hq neq hg
  rw [Finset.sum_congr rfl term,Finset.sum_sub_distrib,cnt,←Finset.mul_sum,
    ←Nat.cast_sum,count_heads hn] at row
  rw [show card x = (card x - 1)+1 by omega,pow_succ]
  linear_combination row


theorem mixed_formula (hw : 1<w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*(p^2*q)) (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    value (w ::ₘ x) = (-1:ℤ)^card x *
      ((x.countPerms:ℤ) + if Tracks x p q 1 0 w then 1 else 0) := by
  obtain ⟨g,hg,hs⟩ := invert_edge (i:=1) (j:=0) (L:=w) hp hq ne hx
    (by rw [he,volume];ring) hw
  rw [cross_cancel hw hx h he hp hq ne hg]
  by_cases hn : g x ≠ 0
  · rw [if_pos (hs.mp hn),(hg.2 hn).1,show (1:ℕ)+0=1 by rfl,pow_succ];ring
  rw [if_neg (mt hs.mpr hn),not_ne_iff.mp hn,sub_zero,add_zero]

#print axioms cross_cancel
#print axioms mixed_formula
end
end FactorPoset.Filter
