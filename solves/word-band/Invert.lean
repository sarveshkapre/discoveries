import Columns

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

def Resolves (p i : ℕ) (x : Bag) (g : Bag → ℤ) : Prop :=
  (∀ z, up x z → ∑ y ∈ cone z, g y = pulse p i z) ∧
    (g x ≠ 0 → g x = (-1:ℤ)^(card x + i) ∧ i+2 ≤ card x ∧
      (card x = i+2 → count p x = i))

lemma peel_product (hp : p.Prime) (h : pulse p i x ≠ 0) :
    ∃ y, x.prod = p^(i+2)*y.prod ∧ p ∉ y ∧ (High 1 x → High 1 y) := by
  obtain ⟨y,rfl,miss⟩ := pulse_div hp h
  refine ⟨y,?_,miss,fun hx => (high_cons.mp (high_add.mp hx).2).2⟩
  rw [prod_add,prod_replicate,prod_cons,pow_add,mul_assoc]

lemma terminal (hp : p.Prime) (hx : High 1 x) (he : x.prod = p^(i+2)*p) :
    Resolves p i x (fun _ => 0) := by
  refine ⟨fun z hz => ?_,by simp⟩
  rw [Finset.sum_const_zero]
  by_contra! g
  obtain ⟨y,e,h,hy⟩ := peel_product hp (Ne.symm g)
  have eq := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (e.symm.trans ((up_prod hz).symm.trans he))
  exact h (by rw [sole_prime hp (hy (high_mono hx hz)) eq];simp)

lemma bottom (hp : p.Prime) (he : x.prod = p^(i+2)*L) (nd : ¬ p ∣ L) :
    Resolves p (i+1) x (fun _ => 0) := by
  refine ⟨fun z hz => ?_,by simp⟩
  rw [Finset.sum_const_zero]
  by_contra! g
  obtain ⟨y,e,_⟩ := peel_product hp (Ne.symm g)
  have eq := he.symm.trans ((up_prod hz).trans e)
  rw [show i+1+2=i+2+1 by omega,pow_succ p (i+2),mul_assoc] at eq
  exact nd ⟨_,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) eq⟩

lemma invert_step {g : Bag → ℤ} (hp : p.Prime) (hx : High 1 x)
    (he : x.prod = p^(i+2)*L) (hl : 1<L) (ne : L ≠ p) (hg : Resolves p (i+1) x g) :
    Resolves p i x (fun z => point (mixed p i L) z - point (plain p (i+2) L) z - g z) := by
  constructor
  · intro z hz
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hg.1 z hz,
      ←pulse_sum hp (high_mono hx hz) ((up_prod hz).symm.trans he) hl]
    ring
  · have sz : card (mixed p i L) = i+2 := by simp [mixed]
    have sp : card (plain p (i+2) L) = i+3 := by simp [plain]
    have mc : count p (mixed p i L) = i := by
      have nn : p ≠ p^2 := by rw [sq];exact (grow hp.one_lt hp.one_lt).ne
      simp only [mixed,count_add,count_replicate_self,count_cons_of_ne nn,count_cons_of_ne ne.symm,
        count_zero,add_zero]
    have pc : count p (plain p (i+2) L) = i+2 := by
      simp only [plain,count_add,count_replicate_self,count_cons_of_ne ne.symm,count_zero,add_zero]
    simp only [point]
    by_cases m : x = mixed p i L
    · subst x
      have n : mixed p i L ≠ plain p (i+2) L := ne_card (by omega)
      have zero : g (mixed p i L) = 0 := by
        by_contra v
        have := (hg.2 v).2.1
        omega
      rw [if_pos rfl,if_neg n,zero,sz,mc,show i+2+i = 2*(i+1) by omega,pow_mul]
      norm_num
    by_cases b : x = plain p (i+2) L
    · subst x
      have zero : g (plain p (i+2) L) = 0 := by
        by_contra v
        have := (hg.2 v).2.2 (by omega)
        omega
      rw [if_neg m,if_pos rfl,zero,sp,show i+3+i = 2*(i+1)+1 by omega,pow_succ,pow_mul]
      norm_num
    rw [if_neg m,if_neg b,sub_zero,zero_sub]
    intro h
    obtain ⟨e,d,_⟩ := hg.2 (neg_ne_zero.mp h)
    rw [e,←add_assoc,pow_succ]
    exact ⟨by ring,by omega,by omega⟩

theorem invert_pulse (hp : p.Prime) (hx : High 1 x) (he : x.prod = p^(i+2)*L)
    (hl : 1 < L) : ∃ g, Resolves p i x g := by
  induction L using Nat.strong_induction_on generalizing i with
  | h L ih =>
    by_cases e : L = p
    · subst L; exact ⟨_,terminal hp hx he⟩
    suffices next : ∃ g, Resolves p (i+1) x g by
      obtain ⟨g,hg⟩ := next
      exact ⟨_,invert_step hp hx he hl e hg⟩
    by_cases dv : p ∣ L
    · obtain ⟨a,rfl⟩ := dv
      have ha : 1<a := by
        by_contra! u
        interval_cases a
        · simp at hl
        · simp at e
      apply ih a (bigger hp.one_lt ha) _ ha
      rw [he,show i+1+2=i+2+1 by omega,pow_succ p (i+2),mul_assoc]
    exact ⟨_,bottom hp he dv⟩

#print axioms invert_pulse
end
end FactorPoset.Filter
