import Extract

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

def plain (p i L : ℕ) := replicate i p + (L ::ₘ (0:Bag))
def mixed (p i L : ℕ) := replicate i p + (p^2 ::ₘ L ::ₘ (0:Bag))

lemma plain_iff (hp : p.Prime) (hx : High 1 x) (he : x.prod = p^i*L)
    (hl : 1 < L) : up x (plain p i L) ↔ i ≤ count p x := by
  induction i generalizing x with
  | zero =>
    simp only [plain,replicate_zero,zero_add,Nat.zero_le,iff_true]
    exact into_single (by simpa using he) hl
  | succ i ih =>
    rw [plain,replicate_succ,cons_add,prime_head hp hx]
    have next (y) (e : x = p ::ₘ y) : up y (plain p i L) ↔ i ≤ count p y := by
      rw [e,prod_cons,pow_succ',mul_assoc] at he
      rw [e,high_cons] at hx
      exact ih hx.2 (Nat.eq_of_mul_eq_mul_left hp.pos he)
    constructor
    · rintro ⟨y,e,hy⟩
      have := (next y e).mp hy
      rw [e,count_cons_self];omega
    · intro h
      obtain ⟨y,e⟩ := exists_cons_of_mem (count_pos.mp (show 0<count p x by omega))
      refine ⟨_,e,(next y e).mpr ?_⟩
      rw [e,count_cons_self] at h;omega

lemma mixed_iff (hp : p.Prime) (hx : High 1 x) (he : x.prod = p^(i+2)*L)
    (hl : 1 < L) :
    up x (mixed p i L) ↔ i+2 ≤ count p x ∨ (i ≤ count p x ∧ p^2 ∈ x) := by
  have ne : p^2 ≠ p := by rw [sq];exact (grow hp.one_lt hp.one_lt).ne'
  induction i generalizing x with
  | zero => rw [mixed,replicate_zero,zero_add,square_target hp hx he hl]; simp [or_comm]
  | succ i ih =>
    rw [mixed,replicate_succ,cons_add,prime_head hp hx]
    have next (y) (e : x = p ::ₘ y) : up y (mixed p i L) ↔
        i+2 ≤ count p y ∨ (i ≤ count p y ∧ p^2 ∈ y) := by
      rw [e,prod_cons,show i+1+2=i+2+1 by omega,pow_succ',mul_assoc] at he
      rw [e,high_cons] at hx
      exact ih hx.2 (Nat.eq_of_mul_eq_mul_left hp.pos he)
    constructor
    · rintro ⟨y,e,hy⟩
      have := (next y e).mp hy
      rw [e,count_cons_self,mem_cons,or_iff_right ne]
      grind
    · intro h
      obtain ⟨y,e⟩ := exists_cons_of_mem (count_pos.mp (show 0<count p x by omega))
      refine ⟨_,e,(next y e).mpr ?_⟩
      rw [e,count_cons_self,mem_cons,or_iff_right ne] at h
      grind

def pulse (p i : ℕ) (x : Bag) : ℤ :=
  if count p x = i ∧ p^2 ∈ x then 1 else 0

theorem pulse_sum (hp : p.Prime) (hx : High 1 x) (he : x.prod = p^(i+2)*L)
    (hl : 1 < L) :
    pulse p i x + pulse p (i+1) x =
      (∑ y ∈ cone x, point (mixed p i L) y) -
      (∑ y ∈ cone x, point (plain p (i+2) L) y) := by
  rw [point_sum,point_sum,if_congr (mixed_iff hp hx he hl) rfl rfl,
     if_congr (plain_iff hp hx he hl) rfl rfl]
  unfold pulse
  split_ifs <;> first | decide | grind

lemma pull_powers (h : i ≤ count p x) : ∃ y, x = replicate i p + y := by
  apply le_iff_exists_add.mp
  apply le_iff_count.mpr
  intro a
  by_cases e : a = p
  · subst a;simpa
  · simp [count_replicate,Ne.symm e]

lemma pulse_div (hp : p.Prime) (h : pulse p i x ≠ 0) :
    ∃ y, x = replicate i p + (p^2 ::ₘ y) ∧ p ∉ y := by
  simp only [pulse,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at h
  have ne : p^2 ≠ p := by rw [sq];exact (grow hp.one_lt hp.one_lt).ne'
  obtain ⟨y,e⟩ := pull_powers h.1.ge
  rw [e,count_add,count_replicate_self,mem_add] at h
  have m := h.2.resolve_left fun hm => ne (mem_replicate.mp hm).2
  obtain ⟨y,rfl⟩ := exists_cons_of_mem m
  refine ⟨y,e,fun hm => ?_⟩
  have := count_pos.mpr (show p ∈ p^2 ::ₘ y from mem_cons_of_mem hm)
  omega

#print axioms pulse_sum
end
end FactorPoset.Filter
