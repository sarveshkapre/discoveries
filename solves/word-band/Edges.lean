import Rectangle
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


def edge (p q i j : ℕ) (x : Bag) : ℤ :=
  if i ≤ count p x ∧ count q x = j ∧ p*q ∈ x then 1 else 0

def folded (p q i j L : ℕ) := blocks p q i j (p*q ::ₘ L ::ₘ 0)
def opened (p q i j L : ℕ) := blocks p q i j (p ::ₘ q ::ₘ L ::ₘ 0)
def volume (p q i j L : ℕ) := p^i * (q^j * (p*q*L))

lemma block_eq (hp : p.Prime) (hq : q.Prime) (hx : High 1 (blocks p q i j x)) :
    up (blocks p q i j x) (blocks p q i j r) ↔ up x r := by
  rw [remove_blocks hp hq hx]
  simp [blocks]

lemma block_prod (hp : p.Prime) (hq : q.Prime)
    (he : (blocks p q i j r).prod = volume p q i j L) :
    r.prod = p*q*L := by
  rw [blocks,prod_add,prod_add,prod_replicate,prod_replicate,volume] at he
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _)
    (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) he)

lemma open_base (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (hx : High 1 x)
    (he : x.prod = p*q*L) (hl : 1<L) :
    up x (p ::ₘ q ::ₘ L ::ₘ 0) ↔ 1 ≤ count p x ∧ 1 ≤ count q x := by
  have e := remove_blocks (i:=1) (j:=1) (r:=L ::ₘ 0) hp hq hx
  have g : blocks p q 1 1 (L ::ₘ 0) = p ::ₘ q ::ₘ L ::ₘ 0 := by
    simp only [blocks,replicate_succ,replicate_zero,cons_add,zero_add]
  rw [←g,e]
  constructor
  · rintro ⟨y,rfl,_⟩
    rw [(block_counts ne).1,(block_counts ne).2]
    omega
  · rintro ⟨u,v⟩
    obtain ⟨r,rfl⟩ := block_split ne u v
    refine ⟨r,rfl,into_single ?_ hl⟩
    rw [blocks,prod_add,prod_add,prod_replicate,prod_replicate,pow_one,pow_one,←mul_assoc] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) he

theorem edges_sum (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (hx : High 1 x)
    (he : x.prod = volume p q i j L) (hl : 1<L) :
    edge p q i j x + edge q p (j+1) i x =
      (∑ y ∈ cone x, point (folded p q i j L) y) -
      (∑ y ∈ cone x, point (opened p q i j L) y) := by
  rw [point_sum,point_sum,folded,opened,edge,edge,mul_comm q p]
  by_cases e : i ≤ count p x ∧ j ≤ count q x
  · obtain ⟨r,rfl⟩ := block_split ne e.1 e.2
    have hr := (high_add.mp (high_add.mp hx).2).2
    have er := block_prod hp hq he
    simp only [block_eq hp hq hx, pq_target hp hq ne hr er hl,open_base hp hq ne hr er hl,
      (block_counts ne).1,(block_counts ne).2,block_mem hp hq]
    split_ifs <;> first | decide | grind
  have none (r : Bag) : ¬up x (blocks p q i j r) := by
    intro h
    obtain ⟨z,rfl,_⟩ := (remove_blocks hp hq hx).mp h
    apply e
    rw [(block_counts ne).1,(block_counts ne).2]
    omega
  rw [if_neg (none _),if_neg (none _)]
  split_ifs <;> first | decide | grind

lemma edge_data (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (h : edge p q i j x ≠ 0) :
    ∃ y, x = blocks p q i j (p*q ::ₘ y) ∧ q ∉ y := by
  simp only [edge,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at h
  obtain ⟨r,rfl⟩ := block_split ne h.1 h.2.1.ge
  obtain ⟨y,rfl⟩ := exists_cons_of_mem ((block_mem hp hq).mp h.2.2)
  have e := h.2.1
  rw [(block_counts ne).2,count_cons_of_ne (bigger hp.one_lt hq.one_lt).ne] at e
  exact ⟨_,rfl,count_eq_zero.mp (by omega)⟩

#print axioms edges_sum
end
end FactorPoset.Filter
