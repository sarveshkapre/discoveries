import Edges
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


/-- The next required letter is q. Divide it out and exchange the roles. -/
inductive Tracks (x : Bag) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | here {p q i j L : ℕ} : 1<L → L≠q →
      (x = folded p q i j L ∨ x = opened p q i j L) → Tracks x p q i j L
  | next {p q i j a : ℕ} : 1<a → Tracks x q p (j+1) i a → Tracks x p q i j (q*a)

def Inverts (p q i j : ℕ) (x : Bag) (g : Bag → ℤ) : Prop :=
  (∀ z, up x z → ∑ y ∈ cone z, g y = edge p q i j z) ∧
    (g x ≠ 0 → g x = (-1:ℤ)^(card x + (i+j)) ∧ i+j+2 ≤ card x ∧
      (card x = i+j+2 → count q x = j))

lemma tracks_iff (hl : 1<L) (ne : L≠q) :
    Tracks x p q i j L ↔ (x = folded p q i j L ∨ x = opened p q i j L) ∨
      ∃ a, L=q*a ∧ 1<a ∧ Tracks x q p (j+1) i a := by
  constructor
  · intro h
    cases h with
    | here _ _ e => exact .inl e
    | next ha h => exact .inr ⟨_,rfl,ha,h⟩
  · rintro (e|⟨a,rfl,ha,h⟩)
    · exact .here hl ne e
    · exact .next ha h

lemma edge_last (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (hx : High 1 x)
    (he : x.prod = volume p q i j q) :
    Inverts p q i j x (fun _ => 0) ∧ ¬ Tracks x p q i j q := by
  refine ⟨⟨fun z hz => ?_,by simp⟩,?_⟩
  · rw [Finset.sum_const_zero]
    by_contra! h
    obtain ⟨y,e,hq'⟩ := edge_data hp hq ne (Ne.symm h)
    have g := high_mono hx hz
    have e' := (up_prod hz).symm.trans he
    rw [e] at g e'
    have eq := block_prod hp hq e'
    rw [prod_cons] at eq
    have hy := (high_cons.mp (high_add.mp (high_add.mp g).2).2).2
    exact hq' (by rw [sole_prime hq hy (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) eq)];simp)
  · suffices g : ∀ L, Tracks x p q i j L → L ≠ q from fun e => g q e rfl
    intro L h
    cases h with
    | here _ n _ => exact n
    | next ha _ => exact (grow hq.one_lt ha).ne'

lemma edge_end (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (he : x.prod = volume p q i j L) (no : ¬q ∣ L) :
    Inverts q p (j+1) i x (fun _ => 0) := by
  refine ⟨fun z hz => ?_,by simp⟩
  rw [Finset.sum_const_zero]
  by_contra! h
  obtain ⟨y,e,_⟩ := edge_data hq hp ne.symm (Ne.symm h)
  have ev : volume p q i j L = volume p q i j (q*y.prod) := by
    rw [←he,up_prod hz,e,blocks,prod_add,prod_add,prod_replicate,prod_replicate,
      prod_cons,volume,pow_succ]
    ring
  unfold volume at ev
  exact no ⟨_, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos)
    (Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _)
      (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) ev))⟩
end
end FactorPoset.Filter
