import Variation.Family

/-!
# A finite multiplication inequality

Each old matched pair is worth a fresh match in its two families.
The rooted optimum at size 2mn has mean at least a quarter of the
product of the rooted means at sizes n and m. A fixed gain at size m
is therefore available starting at every size n ≥ 2.
-/

noncomputable section
namespace Variation
open Variation.Tree

private theorem nonneg_after {n : ℕ} {t : Tree} (ht : t.order ≤ n) (k : ℕ)
    {f : Tree → ℝ} (h : ∀ z, z.order ≤ n+k → 0 ≤ f z) : 0 ≤ after n k f t :=
  (after_const (t.pos.trans_le ht) k 0 t).ge.trans
    (after_mono (f := fun _ => 0) ht k h)

private theorem tip_later {n m k : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (h : 2*m*n ≤ n+k) : r m m / 4 ≤ later n n k k tip tip := by
  have v : tip.order ≤ n := by simp; omega
  have p := r_nonneg m m
  rw [show r m m / 4 = (r m m / 2) / 2 by ring]
  refine family hn h (by positivity) (fun i => mean.nonneg fun t _ =>
    nonneg_after v k fun _ _ => R_nonneg _ _) ?_
  intro i hi
  rw [after_swap (by omega : 0 < n) k tip (fun u t => R t u)]
  apply family hn h p
  · intro j
    exact mean.nonneg fun u _ => mean.nonneg fun t _ => R_nonneg _ _
  intro j hj
  rw [mean.swap]
  exact r_mono hm hm hi hj

private theorem start_root {n k : ℕ} {t : Tree} (ht : t.order ≤ n) (f : Tree → ℝ)
    (h : ∀ {v x y}, Cut v x y → f y ≤ f v) : after n k f tip ≤ after n k f t := by
  induction t with
  | tip => exact le_rfl
  | put x a _ ih =>
    have w := (front x a).after_sum ht k f (fun _ => 0) f fun _ _ _ _ p => by
      rw [zero_add]
      exact h p
    rw [after_const ((put x a).pos.trans_le ht),zero_add] at w
    exact (ih ((front x a).right.le.trans ht)).trans w

private theorem unit_later {n k : ℕ} {t u : Tree}
    (ht : t.order ≤ n) (hu : u.order ≤ n) :
    later n n k k tip tip ≤ later n n k k t u := by
  unfold later
  have p := t.pos.trans_le ht
  refine le_trans (after_mono (show tip.order ≤ n from p) k (g := fun v => after n k (R v) u)
    fun v _ => start_root hu (R v) ?_) (start_root ht _ ?_)
  · intro a x y e
    rw [R_symm v y,R_symm v a]
    exact R_add_left e v
  intro a x y e
  exact after_mono hu k fun z _ => R_add_left e z

theorem Match.restart {n m k : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (h : 2*m*n ≤ n+k)
    {t u : Tree} {i : ℕ} (d : Match t u i) (ht : t.order ≤ n) (hu : u.order ≤ n) :
    r m m / 4 * i ≤ later n n k k t u := by
  induction d with
  | root =>
    rw [Nat.cast_one,mul_one]
    exact (tip_later hn hm h).trans (unit_later ht hu)
  | join p q _ _ a b =>
    rw [Nat.cast_add,mul_add]
    exact (add_le_add (a (p.left.le.trans ht) (q.left.le.trans hu))
      (b (p.right.le.trans ht) (q.right.le.trans hu))).trans (later_join _ _ p q ht hu)

/-- The sizes count vertices, including the initial vertex. -/
theorem multiply_mean {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) :
    r m m / 4 * r n n ≤ r (2*m*n) (2*m*n) := by
  have p : 0 < n := by omega
  obtain ⟨k,u⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left n
    (by omega : 0 < 2*m))
  rw [u,← later_mean p p k k]
  unfold r
  rw [← pair.mul]
  exact pair.mono fun t v ht hv => (optimal t v).restart hn hm u.le ht.le hv.le

end Variation
