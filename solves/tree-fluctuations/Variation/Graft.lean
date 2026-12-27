import Variation.Advance

/-!
# A growth estimate for rectangular means

Even a match chosen before either tree grows can earn another vertex
at every matched pair. Neither independence among the old vertices
nor knowledge of their positions in an optimal match is needed.
-/

noncomputable section
namespace Variation
open Variation.Tree

/-- Conditional mean when both trees continue inside their own populations. -/
def later (n m k l : ℕ) (t u : Tree) :=
  after n k (fun v => after m l (R v) u) t

theorem later_mean {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (k l : ℕ) :
    pair n m (later n m k l) = r (n+k) (m+l) := by
  have a (t : Tree) : mean m (later n m k l t) =
      after n k (fun z => mean (m+l) (R z)) t := by
    unfold later
    rw [after_swap hn k t (fun v u => after m l (R v) u)]
    simp_rw [mean_after hm]
  simp only [pair,a,mean_after hn,r]

theorem later_join {n m : ℕ} (k l : ℕ) {x y a b t u : Tree}
    (p : Cut t x a) (q : Cut u y b) (ht : t.order ≤ n) (hu : u.order ≤ m) :
    later n m k l x y + later n m k l a b ≤ later n m k l t u := by
  refine p.after_sum ht k (fun z => after m l (R z) u)
    (fun v => after m l (R v) y) (fun w => after m l (R w) b) ?_
  intro z _ v w s
  exact q.after_sum hu l _ _ _ fun _ _ _ _ h => R_join s h

theorem another_vertex (v w : Tree) : bonus (bonus 1 v - 1) w ≤ R v w := by
  cases v <;> cases w
  · simpa [bonus] using R_one tip tip
  · simpa [bonus] using R_one tip (put _ _)
  · simpa [bonus] using R_one (put _ _) tip
  · rename_i a b c d
    simp only [bonus, reduceCtorEq, if_false]
    linarith [R_one a c, R_one b d, R_join (front a b) (front c d)]

theorem first_bonus {m : ℕ} (l : ℕ) {u : Tree} (hu : u.order ≤ m) (v : Tree) :
    bonus (hit m l) v ≤ after m l (R v) u := by
  have h : 0 ≤ bonus 1 v - 1 := by unfold bonus; split <;> norm_num
  refine le_trans ?_ (after_mono hu l (fun w _ => another_vertex v w))
  have b := (bonus_paid hu l _ h).1
  by_cases hv : v = tip <;> simpa [bonus,hv] using b

theorem later_one {n m : ℕ} (k l : ℕ) {t u : Tree}
    (ht : t.order ≤ n) (hu : u.order ≤ m) :
    1 + hit n k * hit m l ≤ later n m k l t u := by
  rw [mul_comm]
  exact (bonus_paid ht k _ (hit_nonneg m l)).1.trans
    (after_mono ht k fun v _ => first_bonus l hu v)

theorem Match.later_bound {t u : Tree} {i n m : ℕ} (h : Match t u i)
    (k l : ℕ) (ht : t.order ≤ n) (hu : u.order ≤ m) :
    (1 + hit n k * hit m l) * i ≤ later n m k l t u := by
  induction h with
  | root => simpa using later_one k l ht hu
  | join p q _ _ hi hj =>
    rw [Nat.cast_add,mul_add]
    exact le_trans (add_le_add (hi (p.left.le.trans ht) (q.left.le.trans hu))
      (hj (p.right.le.trans ht) (q.right.le.trans hu))) (later_join k l p q ht hu)

/-- A lower bound valid even when the two growth factors are very different. -/
theorem growth {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (k l : ℕ) :
    (1 + hit n k * hit m l) * r n m ≤ r (n+k) (m+l) := by
  rw [← later_mean hn hm k l, r, ← pair.mul]
  exact pair.mono fun t u ht hu => (optimal t u).later_bound k l ht.le hu.le

theorem r_mono {n m i j : ℕ} (hn : 0 < n) (hm : 0 < m) (h : n ≤ i) (g : m ≤ j) :
    r n m ≤ r i j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le g
  refine le_trans ?_ (growth hn hm k l)
  exact le_mul_of_one_le_left (r_nonneg _ _)
    (le_add_of_nonneg_right (mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)))

end Variation
