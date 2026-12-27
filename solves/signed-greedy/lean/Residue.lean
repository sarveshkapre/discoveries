import Unit

open Finset
namespace SignedGreedy

variable {r : Rule} {a : ℕ → ℤ}

/-- A completed mark is absent from the entire run, including its own block. -/
theorem avoids (g : Greedy r a) (i j : ℕ) : r.old a i ≠ a j := by
  have := r.width
  by_cases late : i+r.h < j
  · have h := (g.ok (j-1)).1 i (by omega)
    rwa [show j-1+1 = j by omega] at h
  · have h := (g.ok (i+r.h-1)).2 (by omega)
    rw [show i+r.h-1+1 = i+r.h by omega, Nat.add_sub_cancel] at h
    unfold Rule.old
    by_cases eq : j = i+r.h
    · rw [eq]; exact h.1
    · exact h.2 j (by omega)

/-- All but the chosen pivot among the earlier coefficients vanish modulo u. -/
def Pivot (r : Rule) (p : ℕ) : Prop :=
  p < r.h ∧ ∀ j < r.h, j ≠ p → r.u ∣ r.c j

theorem pivot_dvd (hs : r.total = 1) {p : ℕ} (hp : Pivot r p) (i : ℕ) :
    r.u ∣ r.old a i - a (i+p) := by
  let z := a (i+p)
  have h : r.u ∣ ∑ j ∈ range r.h, r.c j * (a (i+j)-z) := by
    apply dvd_sum
    intro j hj
    by_cases eq : j = p
    · subst j; simp [z]
    · exact dvd_mul_of_dvd_left (hp.2 j (mem_range.mp hj) eq) _
  have eq : r.old a i - a (i+p) =
      (∑ j ∈ range r.h, r.c j * (a (i+j)-z)) + r.u*(a (i+r.h)-z) := by
    unfold Rule.old Rule.mark
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    unfold Rule.total at hs
    change _ - z = _
    linear_combination z * hs
  rw [eq]
  exact dvd_add h (dvd_mul_right _ _)

/-- In an increasing sequence, moving k selected points along a progression
passes at least k indices. -/
private theorem index_span (g : Greedy r a) (t : ℤ) (ht : 0 < t)
    {x y : ℕ} (k : ℕ) (endpt : a y = a x + t*k)
    (fill : ∀ j : ℕ, j ≤ k → ∃ i, a i = a x + t*j) : x+k ≤ y := by
  induction k generalizing y with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero] at endpt
    exact (g.mono.injective endpt).symm.le
  | succ k ih =>
    obtain ⟨v, hv⟩ := fill k (by omega)
    have up := ih hv (fun j hj => fill j (by omega))
    have vy : v < y := by
      apply g.mono.lt_iff_lt.mp
      rw [hv, endpt, Nat.cast_succ, mul_add, mul_one]
      omega
    omega

def radius (r : Rule) : ℤ := 2 * (r.weight+2) * r.h

theorem radius_ge (r : Rule) : (r.h : ℤ) ≤ radius r := by
  have := Int.mul_le_mul_of_nonneg_right
    (by have := r.weight_pos; omega : 1 ≤ 2*(r.weight+2)) (Int.natCast_nonneg r.h)
  unfold radius; omega

/-- A full progression around z places a short block about the pivot.
Its mark is in the same residue and still within the progression. -/
theorem missing (g : Greedy r a) (hs : r.total = 1) {p : ℕ} (hp : Pivot r p)
    (z : ℤ) : ∃ d : ℤ, -radius r ≤ d ∧ d ≤ radius r ∧ ∀ i, a i ≠ z+r.u*d := by
  by_contra! full
  let t := |r.u|
  have tp : 0 < t := abs_pos.mpr r.last
  have hit (d : ℤ) (lo : -radius r ≤ d) (hi : d ≤ radius r) :
      ∃ i, a i = z+t*d := by
    rcases le_total 0 r.u with pos|neg
    · unfold t; rw [abs_of_nonneg pos]; exact full d lo hi
    · unfold t; rw [abs_of_nonpos neg, neg_mul, ← mul_neg]
      exact full (-d) (by omega) (by omega)
  have rad := radius_ge r
  have ph := hp.1
  obtain ⟨j, hj⟩ := hit 0 (by omega) (by omega)
  rw [mul_zero, add_zero] at hj
  obtain ⟨l, hl⟩ := hit (-r.h : ℤ) (by omega) (by omega)
  obtain ⟨b, hb⟩ := hit (r.h : ℤ) (by omega) (by omega)
  rw [mul_neg] at hl
  have left : l+r.h ≤ j := by
    apply index_span g t tp r.h (by rw [hj,hl]; ring)
    intro k hk
    obtain ⟨v,hv⟩ := hit ((k : ℤ)-r.h) (by omega) (by omega)
    exact ⟨v, by rw [hv,hl]; ring⟩
  have right : j+r.h ≤ b := by
    apply index_span g t tp r.h (by rw [hj]; exact hb)
    intro k hk
    rw [hj]; exact hit k (by omega) (by omega)
  let i := j-p
  have h1 := g.mono.monotone (show l ≤ i by unfold i; omega)
  have h2 := g.mono.monotone (show i+r.h ≤ b by unfold i; omega)
  have h3 := g.mono.monotone (show i ≤ j by unfold i; omega)
  have err := Rule.old_deviation g i hs.ge
  rw [hs, one_mul, abs_le] at err
  have span : a (i+r.h)-a i ≤ 2*t*r.h := by linarith
  have mul := Int.mul_le_mul_of_nonneg_left span
    (show 0 ≤ r.weight+1 by have := r.weight_pos; omega)
  have pos := Int.mul_nonneg tp.le (Int.natCast_nonneg r.h)
  have dist : |r.old a i - z| ≤ t*radius r := by
    rw [abs_le]
    unfold radius
    constructor <;> linarith [err.1, err.2]
  have dvd := pivot_dvd (a := a) hs hp i
  rw [show i+p = j by unfold i; omega, hj] at dvd
  obtain ⟨d, hd⟩ := dvd
  rw [hd,abs_mul] at dist
  have dr := Int.le_of_mul_le_mul_left dist tp
  rw [abs_le] at dr
  obtain ⟨k,hk⟩ := full d dr.1 dr.2
  exact avoids g i k (by omega)

/-- A hit on the trial itself can occur only once, unless it rules out
every trial and the run dies. -/
theorem unique_self (g : Greedy r a) {n : ℕ} (hw : r.h ≤ n+1) {x y : ℤ}
    (hx : r.mark a (n+1-r.h) x = x) (hy : r.mark a (n+1-r.h) y = y) : x = y := by
  unfold Rule.mark at hx hy
  by_cases u : r.u = 1
  · exfalso
    apply ((g.ok n).2 hw).1
    unfold Rule.mark; rw [u, one_mul]
    rw [u, one_mul] at hx
    omega
  · apply mul_left_cancel₀ (sub_ne_zero.mpr u)
    linarith

/-- Conjecture 1.20 in arbitrary length with a single surviving
coefficient position modulo the last coefficient. This includes u = ±1. -/
theorem periodic_of_pivot (g : Greedy r a) (hs : r.total = 1) {p : ℕ}
    (hp : Pivot r p) : PeriodicGaps a := by
  have rr := radius_ge r
  have many (n : ℕ) (x : ℤ) : ∃ y, x ≤ y ∧ y ≤ x+2*radius r ∧
      ∀ j : ℕ, r.mark a (n+1-r.h) y ≠ a j := by
    let z := r.mark a (n+1-r.h) (x+radius r)
    obtain ⟨d, l, u, miss⟩ := missing g hs hp z
    refine ⟨x+radius r+d, by omega, by omega, ?_⟩
    intro j eq
    apply miss j
    rw [← eq]
    unfold z Rule.mark
    ring
  have fresh (n : ℕ) (x : ℤ) (_ : a n < x) :
      ∃ y, x ≤ y ∧ y ≤ x+(4*radius r+1) ∧ Fresh r a n y := by
    obtain ⟨v, lv, hv, mv⟩ := many n x
    obtain ⟨w, lw, hw, mw⟩ := many n (x+2*radius r+1)
    by_cases e : r.mark a (n+1-r.h) v = v
    · refine ⟨w, by omega, by omega, fun h => ⟨?_, fun j _ => mw j⟩⟩
      intro f
      have := unique_self g h e f
      omega
    · exact ⟨v, lv, by omega, fun _ => ⟨e, fun j _ => mv j⟩⟩
  obtain ⟨G, hG⟩ := bounded_of_fresh g hs (B := 4*radius r+1) (by omega) fresh
  exact periodic_of_bounded g hs hG


end SignedGreedy
