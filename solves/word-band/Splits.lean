import Rivals
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


lemma regular (hw : 1<w) (hx : High 1 x) (h : w ∉ x) (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (he : x.prod = w*(p^2*q)) (htp : t ≠ rival p q w)
    (u : up (w ::ₘ x) t) : ∃ g, Represents w x t g := by
  by_cases ht : w ∈ t
  · obtain ⟨r,rfl⟩ := exists_cons_of_mem ht
    refine ⟨point r,?_,?_⟩
    · intro z hz
      rw [point_sum]
      exact if_congr ⟨fun h => stay h _,cancel_common (by omega) (high_mono hx hz)⟩ rfl rfl
    · exact if_congr (fan_marked hw hx h).symm rfl rfl
  rcases peel u with ⟨_,_,rfl⟩ | ⟨a,s,hu,rfl⟩
  · exact (ht (by simp)).elim
  have hs := high_mono hx hu
  by_cases only : ∀ b, w*b ∈ s → a = b
  case neg =>
    push Not at only
    obtain ⟨b,hm,nd⟩ := only
    obtain ⟨r,rfl⟩ := exists_cons_of_mem hm
    simp only [high_cons] at hs
    have hb : 1<b := by
      by_contra! le
      interval_cases b
      · simp at hs
      · exact ht (by simp)
    have e : p^2*q = a*(b*r.prod) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < w by omega)
      rw [←he,up_prod hu,prod_cons,prod_cons];ring
    exact two_rivals hw hp hq ne hx h hs.1 hb hs.2.2 ht u e nd htp
  refine ⟨point (a ::ₘ s),?_,?_⟩
  · intro z _
    rw [point_sum]
    exact if_congr (single_destination hw ht only).symm rfl rfl
  · have e : card x = card (w*a ::ₘ s) ↔ x = a ::ₘ s := by
      refine ⟨fun he => up_same hu (by simp at he ⊢;omega),?_⟩
      rintro rfl; simp
    exact if_congr ((fan_bare hx ht u).trans e).symm rfl rfl

def leftSplit (p q w : ℕ) : Bag := p ::ₘ w*(p*q) ::ₘ 0
def rightSplit (p q w : ℕ) : Bag := p*q ::ₘ w*p ::ₘ 0
def central (p q w : ℕ) : Bag := p ::ₘ q ::ₘ w*p ::ₘ 0

lemma bare_rival (hw : 1<w) (hp : p.Prime) (hq : q.Prime) : w ∉ rival p q w := by
  simp only [rival,mem_cons,notMem_zero,or_false,not_or]
  exact ⟨(grow hw hp.one_lt).ne,(grow hw (hp.one_lt.trans (grow hp.one_lt hq.one_lt))).ne⟩

lemma either_split (hw : 1<w) (hp : p.Prime) (hq : q.Prime) :
    up (w ::ₘ x) (rival p q w) ↔ up x (leftSplit p q w) ∨ up x (rightSplit p q w) :=
  double_path hw (bare_rival hw hp hq) (by simp [Free])

lemma both_splits (hw : 1<w) (hx : High 1 x) (hp : p.Prime) (hq : q.Prime) :
    point (leftSplit p q w) x + point (rightSplit p q w) x =
      if rival p q w ∈ fan w x then 1 else 0 := by
  have ne : leftSplit p q w ≠ rightSplit p q w := by
    intro h
    have hm : p ∈ rightSplit p q w := by rw [←h];simp [leftSplit]
    have pp : p ≠ p*q := (grow hp.one_lt hq.one_lt).ne
    simp [rightSplit,pp,(bigger hw hp.one_lt).ne] at hm
  have eq : rival p q w ∈ fan w x ↔ x = leftSplit p q w ∨ x = rightSplit p q w := by
    constructor
    · intro h
      have u := (through hx _ _).mpr (show ∃ y, up x y ∧ rival p q w ∈ fan w y from ⟨x,.refl,h⟩)
      have e := (fan_bare hx (bare_rival hw hp hq) u).mp h
      rcases (either_split hw hp hq).mp u with g|g
      · left;exact up_same g (by simpa [rival,leftSplit] using e.le)
      · right;exact up_same g (by simpa [rival,rightSplit] using e.le)
    · intro e
      have u := (either_split (x:=x) hw hp hq).mpr (by
        rcases e with rfl|rfl
        · exact .inl .refl
        · exact .inr .refl)
      apply (fan_bare hx (bare_rival hw hp hq) u).mpr
      rcases e with rfl|rfl <;> simp [leftSplit,rightSplit,rival]
  rw [if_congr eq rfl rfl]
  unfold point
  split_ifs <;> first | decide | grind


lemma cross_formula (hw : 1<w) (hx : High 1 x) (he : x.prod = w*(p^2*q)) (hp : p.Prime)
    (hq : q.Prime) (ne : p≠q) :
    ((if up x (leftSplit p q w) then 1 else 0) + (if up x (rightSplit p q w) then 1 else 0) : ℤ)
        - ((if up x (central p q w) then 1 else 0) + edge p q 1 0 x) =
    if up (w ::ₘ x) (rival p q w) then 1 else 0 := by
  have hwp := hw.trans (grow hw hp.one_lt)
  have e : x.prod = p*q*(w*p) := by rw [he];ring
  have u : up x (leftSplit p q w) ↔ 1 ≤ count p x :=
    prime_target hp hx (by rw [he];ring) (hw.trans (grow hw (hp.one_lt.trans (grow hp.one_lt hq.one_lt))))
  have v : up x (rightSplit p q w) ↔ p*q ∈ x ∨ (1 ≤ count p x ∧ 1 ≤ count q x) :=
    pq_target hp hq ne hx e hwp
  have f : up x (central p q w) ↔ 1 ≤ count p x ∧ 1 ≤ count q x :=
    open_base hp hq ne hx e hwp
  rw [if_congr (either_split hw hp hq) rfl rfl]
  simp only [edge,u,v,f]
  split_ifs <;> first | decide | grind

theorem correction {g : Bag → ℤ} (hw : 1<w) (hx : High 1 x) (he : x.prod = w*(p^2*q))
    (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (hg : Inverts p q 1 0 x g) :
    ∃ f : Bag → ℤ, (∀ z, up x z → ∑ y ∈ cone z, f y =
        if up (w ::ₘ z) (rival p q w) then 1 else 0) ∧
      f x = (if rival p q w ∈ fan w x then 1 else 0) - (point (central p q w) x + g x) := by
  refine ⟨fun y => point (leftSplit p q w) y + point (rightSplit p q w) y -
    (point (central p q w) y + g y),?_,by rw [←both_splits hw hx hp hq]⟩
  intro z hz
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,point_sum,point_sum,Finset.sum_add_distrib,point_sum,
    hg.1 z hz]
  exact cross_formula hw (high_mono hx hz) ((up_prod hz).symm.trans he) hp hq ne

#print axioms regular
#print axioms correction
end
end FactorPoset.Filter
