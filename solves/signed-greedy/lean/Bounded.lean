import Count
import Growth

open Finset
namespace SignedGreedy

variable {r : Rule} {a : ℕ → ℤ}

private theorem scale {y D : ℤ} (hd : 1 ≤ D) (hy : (4*D)*(4*D) ≤ y) :
    ∃ M : ℤ, D ≤ M ∧ y ≤ M*M ∧ D*M ≤ y := by
  let m : ℤ := Nat.sqrt y.toNat
  have yp := (mul_self_nonneg (4*D)).trans hy
  have up : y < (m+1)*(m+1) := by
    have h := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt y.toNat)
    rw [Int.toNat_of_nonneg yp, Int.natCast_mul, Nat.cast_succ] at h
    exact h
  have lo : m*m ≤ y := by
    have h := Int.ofNat_le.mpr (Nat.sqrt_le y.toNat)
    rw [Int.toNat_of_nonneg yp, Int.natCast_mul] at h
    exact h
  have mz : 0 ≤ m := Int.natCast_nonneg _
  have big : 4*D < m+1 := by
    by_contra! neg
    have bad := mul_le_mul neg neg (by omega : 0 ≤ m+1) (by omega : 0 ≤ 4*D)
    omega
  refine ⟨m+1, by omega, up.le, ?_⟩
  have h := Int.mul_le_mul_of_nonneg_right (show 2*D ≤ m by omega) mz
  have l := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (show 0 ≤ D by omega)
  linarith

/-- The trial at every future step stays above all earlier terms.
The bound uses only h gaps before the cut and at most h newer gaps. -/
theorem future (g : Greedy r a) (hs : 2 ≤ r.total) {b n : ℕ} {H x : ℤ}
    (hb : r.h ≤ b) (hn : b ≤ n) (pH : 0 ≤ H)
    (quietAt : 2*r.weight*(a b-a (b-r.h)) ≤ a b)
    (small : 2*r.weight*r.h*H ≤ a b)
    (recent : ∀ i, b ≤ i → i < n → gap a i ≤ H)
    (lo : a n < x) (hi : x ≤ a n+H) :
    x < r.mark a (n+1-r.h) x := by
  let i := n+1-r.h
  have hp := r.width
  have lower := g.mono.monotone (show b-r.h ≤ i by unfold i; omega)
  have upper := g.mono.monotone (show i ≤ n by unfold i; omega)
  have err := Rule.deviation g i x (by omega) (by
    intro j hj
    have := g.mono.monotone (show i+j ≤ n by unfold i; omega)
    omega)
  rw [abs_le] at err
  let k := max b i
  have kn : k ≤ n := by unfold k; omega
  have dist : a n - a k ≤ ((n : ℤ)-k)*H := by
    have localBound : ∀ p : ℕ, k ≤ p → p ≤ n → a p - a k ≤ ((p : ℤ)-k)*H := by
      intro p hkp
      induction p, hkp using Nat.le_induction with
      | base => simp
      | succ p hkp ih =>
        intro hpn
        have inc := recent p (by unfold k at hkp; omega) (by omega)
        unfold gap at inc
        rw [Nat.cast_succ]
        linarith [ih (by omega)]
    exact localBound _ kn le_rfl
  have part : a k - a i ≤ a b - a (b-r.h) := by
    have past := g.mono.monotone (Nat.sub_le b r.h)
    unfold k
    rcases le_total i b with h|h
    · rw [max_eq_left h]; omega
    · rw [max_eq_right h]; omega
  have fac : (n : ℤ)-k+1 ≤ r.h := by unfold k i; omega
  have span : x-a i ≤ a b-a (b-r.h)+r.h*H := by
    linarith [Int.mul_le_mul_of_nonneg_right fac pH]
  have order := g.mono.monotone hn
  have positive := g.lower b
  have push := Int.mul_le_mul_of_nonneg_left span r.weight_pos.le
  have main := Int.mul_le_mul_of_nonneg_right hs (show 0 ≤ x by omega)
  change x < r.mark a i x
  linarith [err.1]

/-- Thanh, Conjecture 1.17. No restriction on intermediate signs
or the first coefficient is needed. Includes all nonzero last coefficients. -/
theorem bounded_of_total_ge_two (g : Greedy r a) (hs : 2 ≤ r.total) :
    ∃ G : ℤ, ∀ n, gap a n ≤ G := by
  let K := 2*r.mass+3+2*r.cost
  have kp : 1 ≤ K := by
    have h := mass_pos r (by omega)
    have k := cost_pos r (by omega)
    unfold K; omega
  have hw := r.weight_pos
  have ph : 0 < (r.h : ℤ) := Int.ofNat_lt.mpr r.width
  let D := 2*r.weight*r.h*K+K
  have dk : K ≤ D := by
    have := Int.mul_pos (Int.mul_pos (show 0 < 2*r.weight by omega) ph) (show 0 < K by omega)
    unfold D; omega
  obtain ⟨b, large, hb, q⟩ := quiet g ((4*D)*(4*D)).toNat (2*r.weight) (by omega)
  have := g.lower b
  obtain ⟨M, md, m2, sml⟩ := scale (by omega : 1 ≤ D) (by omega : (4*D)*(4*D) ≤ a b)
  let H := K*M
  have hp : 0 < H := Int.mul_pos (by omega) (by omega)
  have hu : H ≤ M*M := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hsmall : 2*r.weight*r.h*H ≤ a b := by
    unfold D at sml; unfold H at *; linarith
  have early (i : ℕ) (hi : i < b) : gap a i ≤ M*M := by
    have := g.mono.monotone (show i+1 ≤ b from hi)
    have := g.lower i
    unfold gap; omega
  suffices late : ∀ n, b ≤ n → gap a n ≤ H by
    refine ⟨M*M, fun n => ?_⟩
    rcases lt_or_ge n b with h|h
    · exact early n h
    · exact (late n h).trans hu
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have recent (i) (h : b ≤ i) (hi : i < n) := ih i hi h
    have hg (i) (hi : i < n) : gap a i ≤ M*M := by
      rcases lt_or_ge i b with h|h
      · exact early i h
      · exact (recent i h hi).trans hu
    by_contra! big
    have cnt := count_all g hs (by omega : 1 ≤ M) hp.le hu hg
    have all := cover (hits r a n H) (r.old a) (a n) (a n+H) (by
      intro x lo hi
      have push := future g hs hb hn hp.le q hsmall recent lo hi
      by_contra! miss
      have ok : r.Allowed a n x := by
        refine ⟨?_, fun _ => ⟨ne_of_gt push, fun j hj => ?_⟩⟩
        · intro i ilt eq
          have := r.width
          exact miss i (mem_filter.mpr ⟨mem_range.mpr (by omega), ilt, eq.symm ▸ lo, eq.symm ▸ hi⟩) eq
        · have := g.mono.monotone hj; omega
      have := g.least n x lo ok
      unfold gap at big; omega)
    unfold H K at cnt all
    linarith

end SignedGreedy
