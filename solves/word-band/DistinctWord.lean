import Many
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


open FactorPoset.Bounds

lemma envelope (i k : ℕ) :
    (((i+2+1).ascFactorial k):ℝ) * ((2/3:ℝ)^i / 16) = cost (i+2) k := by
  have ht := Nat.factorial_pos (i+2)
  unfold cost
  rw [← Nat.factorial_mul_ascFactorial,Nat.cast_mul,pow_add,pow_add,div_pow]
  field_simp
  norm_num

lemma space (k : ℕ) (hw : 1<w) (hy : High 1 y) (le : y.prod ≤ w) :
    (card y+1).ascFactorial k * y.countPerms < w^2 * floorProd k := by
  have fin : (k+1).factorial < w^2 * floorProd k := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (product_min k))
    exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (one_lt_pow₀ hw (by decide : 2≠0))
  by_cases small : card y < 2
  · by_cases h : y = 0
    · subst y
      rw [card_zero,countPerms_zero,mul_one,zero_add,Nat.one_ascFactorial]
      exact lt_of_le_of_lt (Nat.factorial_le (by omega)) fin
    have hn := card_pos.mpr h
    obtain ⟨a,rfl⟩ := card_eq_one.mp (show card y = 1 by omega)
    have e : (a ::ₘ (0:Bag)).countPerms = 1 := by rw [words_fresh (notMem_zero _)];simp
    change (card (a ::ₘ (0:Bag))+1).ascFactorial k * (a ::ₘ (0:Bag)).countPerms < _
    rw [e,card_cons,card_zero,zero_add,mul_one]
    have g := Nat.factorial_mul_ascFactorial 1 k
    rw [Nat.factorial_one,one_mul,add_comm 1 k] at g
    rw [g]
    exact fin
  let i := card y - 2
  have e : card y = i+2 := by unfold i;omega
  have h := tail_weight hy e
  have hy0 : 0<y.prod := prod_pos fun a ha => by have := hy a ha;omega
  have left := mul_le_mul_of_nonneg_left h (show 0 ≤ (((i+2+1).ascFactorial k):ℝ) by positivity)
  rw [←mul_assoc,envelope] at left
  have b := mul_lt_mul_of_pos_right ((at_peak (i+2) k).trans_lt (peak_sieve k))
    (show 0 < (y.prod:ℝ)^2 by positivity)
  have gg : (i+2+1).ascFactorial k * y.countPerms < floorProd k * y.prod^2 := by
    exact_mod_cast left.trans_lt b
  rw [e,mul_comm (w^2)]
  exact gg.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))

theorem distinct_word (hw : 1<w) (hx : High 1 x) (hd : Squarefree d)
    (he : x.prod = w*d) : x.countPerms < w^2*d := by
  let S := d.primeFactors
  have pe : (∏ a ∈ S, a) = d := Nat.prod_primeFactors_of_squarefree hd
  have hp : ∀ a ∈ S, Nat.Prime a := fun _ m => Nat.prime_of_mem_primeFactors m
  have h : (1:ℕ)*x.prod = w*S.val.prod := by
    have c : S.val.prod = d := by
      change (S.val.map id).prod = d at pe
      rwa [Multiset.map_id] at pe
    rw [c,one_mul,he]
  obtain ⟨y,hy,le,_,g⟩ := strip_primes hw hx (s:=S.val) (fun a m => hp a m) h
  have lower := min_product S hp
  rw [pe] at lower
  exact (g.trans_lt (space S.card hw hy le)).trans_le (Nat.mul_le_mul_left _ lower)

#print axioms distinct_word
end
end FactorPoset.Filter
