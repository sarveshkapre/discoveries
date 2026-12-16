import Columns
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


lemma pq_factors (hp : p.Prime) (hq : q.Prime) (hx : High 1 x) (he : x.prod = p*q) :
    x = p*q ::ₘ 0 ∨ x = p ::ₘ q ::ₘ 0 := by
  obtain ⟨a,r,rfl,⟨b,rfl⟩⟩ := contains_prime hp (show p ∣ x.prod by rw [he];exact dvd_mul_right ..)
  rw [prod_cons,mul_assoc] at he
  have eq := Nat.eq_of_mul_eq_mul_left hp.pos he
  rcases (Nat.dvd_prime hq).mp (show b ∣ q from ⟨_,eq.symm⟩) with e|e
  · subst b
    rw [one_mul] at eq
    right;rw [mul_one,sole_prime hq (high_cons.mp hx).2 eq]
  · subst b
    left
    rw [one_factor (high_cons.mp hx).2 (Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using eq))]

lemma pq_target (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (hx : High 1 x)
    (he : x.prod = p*q*L) (hl : 1<L) :
    up x (p*q ::ₘ L ::ₘ 0) ↔ p*q ∈ x ∨ (1 ≤ count p x ∧ 1 ≤ count q x) := by
  constructor
  · intro h
    obtain ⟨u,v,rfl,hg,_⟩ := isolate h
    rcases pq_factors hp hq (high_add.mp hx).1 (by simpa using up_prod hg) with e|e
    · left;rw [e,cons_add];simp
    · right;rw [e,cons_add,cons_add,count_cons_self,count_cons_of_ne ne.symm,count_cons_self];omega
  · rintro (hm|⟨hm,hm'⟩)
    · obtain ⟨y,rfl⟩ := exists_cons_of_mem hm
      rw [prod_cons] at he
      exact stay (into_single (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) he) hl) _
    obtain ⟨y,rfl⟩ := exists_cons_of_mem (count_pos.mp hm)
    rw [count_cons_of_ne ne.symm] at hm'
    obtain ⟨v,rfl⟩ := exists_cons_of_mem (count_pos.mp hm')
    rw [prod_cons,prod_cons,←mul_assoc] at he
    exact (join p q v).reach.trans
      (stay (into_single (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) he) hl) _)

def blocks (p q i j : ℕ) (r : Bag) := replicate i p + (replicate j q + r)

lemma remove_heads (hp : p.Prime) (hx : High 1 x) :
    up x (replicate i p + r) ↔ ∃ y, x = replicate i p + y ∧ up y r := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [replicate_succ,cons_add,prime_head hp hx]
    constructor
    · rintro ⟨z,rfl,hz⟩
      obtain ⟨y,ey,hy⟩ := (ih (high_cons.mp hx).2).mp hz
      exact ⟨y,by rw [ey,cons_add],hy⟩
    · rintro ⟨y,rfl,hy⟩
      rw [cons_add,high_cons] at hx
      exact ⟨_,cons_add ..,(ih hx.2).mpr ⟨y,rfl,hy⟩⟩

lemma remove_blocks (hp : p.Prime) (hq : q.Prime) (hx : High 1 x) :
    up x (blocks p q i j r) ↔ ∃ y, x = blocks p q i j y ∧ up y r := by
  unfold blocks
  rw [remove_heads hp hx]
  constructor
  · rintro ⟨u,rfl,hu⟩
    obtain ⟨y,rfl,hy⟩ := (remove_heads hq (high_add.mp hx).2).mp hu
    exact ⟨y,rfl,hy⟩
  · rintro ⟨y,rfl,hy⟩
    exact ⟨_,rfl,(remove_heads hq (high_add.mp hx).2).mpr ⟨_,rfl,hy⟩⟩

lemma block_counts (ne : p ≠ q) :
    count p (blocks p q i j r) = i + count p r ∧
    count q (blocks p q i j r) = j + count q r := by
  simp [blocks,count_replicate,ne,ne.symm]

lemma block_split (ne : p ≠ q) (hi : i ≤ count p x) (hj : j ≤ count q x) :
    ∃ r, x = blocks p q i j r := by
  obtain ⟨u,rfl⟩ := pull_powers hi
  simp [count_replicate,ne] at hj
  obtain ⟨r,rfl⟩ := pull_powers hj
  exact ⟨r,rfl⟩

lemma block_mem (hp : p.Prime) (hq : q.Prime) :
    p*q ∈ blocks p q i j r ↔ p*q ∈ r := by
  simp [blocks,mem_replicate,(bigger hp.one_lt hq.one_lt).ne',
    (grow hp.one_lt hq.one_lt).ne']

#print axioms pq_target
#print axioms remove_blocks
end
end FactorPoset.Filter
