import Destinations

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

def firstPair (p w : ℕ) : Bag := p ::ₘ w*p^2 ::ₘ 0
def secondPair (p w : ℕ) : Bag := p^2 ::ₘ w*p ::ₘ 0
def repeatedPair (p w : ℕ) : Bag := p ::ₘ p ::ₘ w*p ::ₘ 0

lemma pivot_free (hw : 1<w) (hp : p.Prime) : w ∉ pivot p w := by
  simp only [pivot,mem_cons,notMem_zero,or_false,not_or]
  exact ⟨(grow hw hp.one_lt).ne,(grow hw (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0))).ne⟩

lemma destinations (hw : 1<w) (hp : p.Prime) :
    up (w ::ₘ x) (pivot p w) ↔ up x (firstPair p w) ∨ up x (secondPair p w) :=
  double_path hw (pivot_free hw hp) (by simp [Free])

lemma pair_sum (hw : 1<w) (hx : High 1 x) (hp : p.Prime) :
    point (firstPair p w) x + point (secondPair p w) x =
      if pivot p w ∈ fan w x then 1 else 0 := by
  have ne : firstPair p w ≠ secondPair p w := by
    intro h
    have hm : p ∈ secondPair p w := by rw [←h];simp [firstPair]
    have pp : p ≠ p^2 := by rw [sq];exact (grow hp.one_lt hp.one_lt).ne
    simp [secondPair,pp,(bigger hw hp.one_lt).ne] at hm
  have eq : pivot p w ∈ fan w x ↔ x = firstPair p w ∨ x = secondPair p w := by
    constructor
    · intro h
      have u := (through hx _ _).mpr (show ∃ y, up x y ∧ pivot p w ∈ fan w y from ⟨x,.refl,h⟩)
      have e := (fan_bare hx (pivot_free hw hp) u).mp h
      rcases (destinations hw hp).mp u with g|g
      · left;exact up_same g (by simpa [pivot,firstPair] using e.le)
      · right;exact up_same g (by simpa [pivot,secondPair] using e.le)
    · intro e
      have u := (destinations (x:=x) hw hp).mpr (by
        rcases e with rfl|rfl
        · exact .inl .refl
        · exact .inr .refl)
      apply (fan_bare hx (pivot_free hw hp) u).mpr
      rcases e with rfl|rfl <;> simp [firstPair,secondPair,pivot]
  rw [if_congr eq rfl rfl]
  unfold point
  split_ifs <;> first | decide | grind

lemma pair_formula (hw : 1<w) (hx : High 1 x) (he : x.prod = w*p^3) (hp : p.Prime) :
    ((if up x (firstPair p w) then 1 else 0) + (if up x (secondPair p w) then 1 else 0) : ℤ)
        - ((if up x (repeatedPair p w) then 1 else 0) + pulse p 1 x) =
    if up (w ::ₘ x) (pivot p w) then 1 else 0 := by
  have hwp := hw.trans (grow hw hp.one_lt)
  have e : x.prod = p^2*(w*p) := by rw [he];ring
  have u : up x (firstPair p w) ↔ 1 ≤ count p x :=
    prime_target hp hx (by rw [he];ring) (hw.trans (grow hw (one_lt_pow₀ hp.one_lt (by decide : 2≠0))))
  have v : up x (secondPair p w) ↔ p^2 ∈ x ∨ 2 ≤ count p x :=
    square_target hp hx e hwp
  have f : up x (repeatedPair p w) ↔ 2 ≤ count p x := by
    have g := plain_iff hp hx e hwp
    simpa [repeatedPair,plain,replicate_succ,cons_add] using g
  rw [if_congr (destinations hw hp) rfl rfl]
  simp only [pulse,u,v,f]
  split_ifs <;> first | decide | grind

theorem corrected {g : Bag → ℤ} (hw : 1<w) (hx : High 1 x) (he : x.prod = w*p^3)
    (hp : p.Prime) (hg : Resolves p 1 x g) :
    ∃ f : Bag → ℤ, (∀ z, up x z → ∑ y ∈ cone z, f y =
        if up (w ::ₘ z) (pivot p w) then 1 else 0) ∧
      f x = (if pivot p w ∈ fan w x then 1 else 0) - (point (repeatedPair p w) x + g x) := by
  refine ⟨fun y => point (firstPair p w) y + point (secondPair p w) y -
    (point (repeatedPair p w) y + g y),?_,by rw [←pair_sum hw hx hp]⟩
  intro z hz
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,point_sum,
    point_sum,point_sum,hg.1 z hz]
  exact pair_formula hw (high_mono hx hz) ((up_prod hz).symm.trans he) hp

#print axioms corrected
end
end FactorPoset.Filter
