import Rule

open Finset
namespace SignedGreedy

variable {a : ℕ → ℤ} {u : ℤ} {hu : u ≠ 0}

/-- The sum-one pair (1-u, u). -/
def pair (u : ℤ) (hu : u ≠ 0) : Rule := ⟨1, fun _ => 1-u, u, by decide, hu⟩

/-- A term d behind the current endpoint is already chosen. -/
def Past (a : ℕ → ℤ) (n : ℕ) (d : ℤ) := ∃ i ≤ n, a n - a i = d

/-- There is a completed mark d ahead of the current endpoint. -/
def Ahead (a : ℕ → ℤ) (u : ℤ) (n : ℕ) (d : ℤ) :=
  ∃ i < n, a i + u * gap a i = a n + d

theorem pair_allowed (n : ℕ) (d : ℤ) :
    (pair u hu).Allowed a n (a n + d) ↔
    ¬ Ahead a u n d ∧ u*d ≠ d ∧ ¬ Past a n (-(u*d)) := by
  have old (i : ℕ) : (pair u hu).old a i = a i + u * gap a i := by
    simp [pair, Rule.old, Rule.mark, gap]; ring
  have trial : (pair u hu).mark a n (a n + d) = a n + u*d := by
    simp [pair, Rule.mark]; ring
  unfold Rule.Allowed
  simp only [show (pair u hu).h = 1 from rfl, Nat.add_sub_cancel, old, trial,
    Nat.succ_le_iff, Nat.zero_lt_succ, true_implies, ne_eq, add_right_inj]
  unfold Ahead Past
  simp only [not_exists, not_and]
  constructor
  · rintro ⟨h, hn, hb⟩
    exact ⟨h, hn, fun i hi he => hb i hi (by omega)⟩
  · rintro ⟨h, hn, hb⟩
    exact ⟨h, hn, fun i hi he => hb i hi (by omega)⟩

theorem back_allowed {t : ℤ} {ht : -t ≠ 0} (g : Greedy (pair (-t) ht) a)
    (pos : 0 < t) (n : ℕ) {d : ℤ} (hd : 0 < d) :
    (pair (-t) ht).Allowed a n (a n + d) ↔ ¬ Past a n (t*d) := by
  have posd := Int.mul_pos pos hd
  have noMark : ¬ Ahead a (-t) n d := by
    rintro ⟨i, hi, he⟩
    have pg : 0 < gap a i := sub_pos.mpr (g.step i)
    have := Int.mul_pos pos pg
    have := g.mono hi
    rw [neg_mul] at he
    omega
  rw [pair_allowed, neg_mul, neg_neg]
  exact ⟨fun h => h.2.2, fun h => ⟨noMark, by omega, h⟩⟩

/-- For (t+1,-t), a proposed long gap forces y-t to be chosen.
Its successor then witnesses a forbidden earlier choice. -/
theorem back_bound {t : ℤ} {ht : -t ≠ 0} (g : Greedy (pair (-t) ht) a)
    (pos : 0 < t) (n : ℕ) : gap a n ≤ t+1 := by
  by_contra! big
  have forced (d : ℤ) (hd : 0 < d) (upper : d ≤ t+1) : Past a n (t*d) := by
    by_contra no
    have := g.least n (a n + d) (by omega) ((back_allowed g pos n hd).2 no)
    unfold gap at big
    omega
  obtain ⟨i, hi, e⟩ := forced 1 (by decide) (by omega)
  rw [mul_one] at e
  have ilt : i < n := by
    by_contra! rev
    rw [show i = n by omega] at e
    omega
  have gi : 0 < gap a i := sub_pos.mpr (g.step i)
  have up : gap a i ≤ t := by
    have := g.mono.monotone (show i+1 ≤ n from ilt)
    unfold gap; omega
  obtain ⟨j, _, hj⟩ := forced (gap a i + 1) (by omega) (by omega)
  have eq : a i - a j = t * gap a i := by rw [mul_add, mul_one] at hj; omega
  have ji : j ≤ i := by
    by_contra! ji
    have := g.mono ji
    have := Int.mul_pos pos gi
    omega
  have ok := g.ok i
  rw [show a (i+1) = a i + gap a i by unfold gap; omega] at ok
  exact (back_allowed g pos i gi).1 ok ⟨j, ji, eq⟩

end SignedGreedy
