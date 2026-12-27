import Variation.Tangent
import Variation.Recurrence

/-!
# The arithmetic-mean charge

We use the moment strategy of the earlier public upper bound by
mattk7, kenja-b and perturbedmuffin. In the present representation
we can charge the root too. Its cost is exactly the leftover mass.
-/

noncomputable section
namespace Variation.Gap
open Variation.Tree Finset

variable {n m : ℕ}

def price (n m i j : ℕ) := ((i:ℝ)/n + (j:ℝ)/m)/2

theorem price_pos (hn : 0 < n) (hm : 0 < m) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    0 < price n m i j := by unfold price; positivity

theorem price_full (hn : 0 < n) (hm : 0 < m) : price n m n m = 1 := by
  rw [price, div_self (by positivity : (n:ℝ) ≠ 0),div_self (by positivity : (m:ℝ) ≠ 0)]
  norm_num

theorem price_cut {t u x y a b : Tree} (v : Cut t x a) (w : Cut u y b) (n m : ℕ) :
    price n m t.order u.order = price n m x.order y.order + price n m a.order b.order := by
  rw [← v.split, ← w.split]
  simp only [price,Nat.cast_add,add_div]
  ring

def toll (q n m : ℕ) (x y : Tree) := R x y ^ (q+1) / price n m x.order y.order ^ q

def bill (q n m : ℕ) (t u : Tree) :=
  1 / price n m 1 1 ^ q + both (fun x y _ _ => toll q n m x y) t u

theorem linear_cost {t u : Tree} {k : ℕ} (h : Match t u k) (hn : 0 < n)
    (hm : 0 < m) (q : ℕ) {z : ℝ} (hz : 0 < z) :
    ((q:ℝ)+1)*z^q*k ≤ bill q n m t u + q*z^(q+1)*price n m t.order u.order := by
  have pos (a b : Tree) : 0 ≤ toll q n m a b :=
    div_nonneg (pow_nonneg (R_nonneg _ _) _) (pow_nonneg (price_pos hn hm a.pos b.pos).le _)
  induction h with
  | root t u =>
    have c := charged (x := 1) zero_le_one hz (price_pos hn hm (by decide : 0 < 1)
      (by decide : 0 < 1)) q
    have g : price n m 1 1 ≤ price n m t.order u.order := by
      unfold price
      gcongr
      · exact t.pos
      · exact u.pos
    rw [Nat.cast_one, bill]
    rw [one_pow] at c
    exact c.trans (add_le_add (le_add_of_nonneg_right (both_pos _ _ fun _ _ _ _ _ _ => pos _ _))
      (mul_le_mul_of_nonneg_left g (by positivity)))
  | @join t u x y a b i j p v s _ _ ih =>
    have d := both_retain p v (fun i j _ _ => toll q n m i j) (fun i j _ _ => pos i j)
      (fun _ _ _ _ _ _ _ _ => le_rfl)
    have f := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.le)
      (by positivity : 0 ≤ ((q:ℝ)+1)*z^q)).trans
      (charged (R_nonneg x y) hz (price_pos hn hm x.pos y.pos) q)
    change _ ≤ toll q n m x y + _ at f
    rw [bill] at ih ⊢
    rw [Nat.cast_add,price_cut p v n m]
    linarith only [d,f,ih]

theorem bound {t u : Tree} (ht : t.order = n) (hu : u.order = m) (q : ℕ) :
    R t u ^ (q+1) ≤ bill q n m t u := by
  have hn := t.pos.trans_eq ht
  have hm := u.pos.trans_eq hu
  have h := linear_cost (optimal t u) hn hm q (zero_lt_one.trans_le (R_one t u))
  rw [ht,hu,price_full hn hm,mul_one,pow_succ] at h
  change ((q:ℝ)+1)*R t u^q * R t u ≤ _ at h
  rw [pow_succ]
  linarith

theorem grid (hn : 0 < n) (hm : 0 < m) (q : ℕ) :
    moment R (q+1) n m ≤ 1 / price n m 1 1 ^ q +
      mass n (fun i => mass m (fun j => moment R (q+1) i j / price n m i j ^ q)) := by
  refine le_trans (pair.mono (n := n) (m := m) fun _ _ ht hu => bound ht hu q) ?_
  unfold bill
  rw [pair.add, pair.const hn hm,cut_branches]
  refine add_le_add le_rfl (mass_mono fun i _ _ => mass_mono fun j _ _ => ?_)
  rw [moment,← pair.div]
  exact pair.mono fun x y hx hy => by rw [toll,hx,hy]

end Variation.Gap
