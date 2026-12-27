import Locality
import Packing

open Finset
namespace SignedGreedy

variable {r : Rule} {a : ℕ → ℤ}

/-- Coefficients in the linear error term for the count. -/
def Rule.mass (r : Rule) := r.weight + r.total
def Rule.cost (r : Rule) : ℤ := r.h * (2 * r.mass * r.h + 2)

theorem mass_pos (r : Rule) (hs : 1 ≤ r.total) : 0 < r.mass := by
  unfold Rule.mass; have := r.weight_pos; omega

theorem cost_pos (r : Rule) (hs : 1 ≤ r.total) : 0 < r.cost := by
  have hh : 0 < (r.h : ℤ) := Int.ofNat_lt.mpr r.width
  have h := Int.mul_pos (mass_pos r hs) hh
  unfold Rule.cost
  exact Int.mul_pos hh (by linarith)

def hits (r : Rule) (a : ℕ → ℤ) (n : ℕ) (H : ℤ) : Finset ℕ :=
  (range n).filter fun i => i+r.h ≤ n ∧ a n < r.old a i ∧ r.old a i ≤ a n + H

theorem count_long (g : Greedy r a) (hs : 1 ≤ r.total) {n : ℕ} {M : ℤ}
    (hm : 1 ≤ M) (hg : ∀ i, i < n → gap a i ≤ M*M) (s : Finset ℕ)
    (loc : ∀ i ∈ s, i+r.h ≤ n ∧ a n < r.old a i ∧ r.old a i ≤ a n+M*M)
    (long : ∀ i ∈ s, M ≤ a (i+r.h)-a i) :
    (s.card : ℤ) ≤ r.cost*M := by
  have hh : 0 < (r.h : ℤ) := Int.ofNat_lt.mpr r.width
  let E := r.mass * (r.h * (M*M))
  have em : 0 ≤ E := Int.mul_nonneg (mass_pos r hs).le
    (Int.mul_nonneg hh.le (mul_self_nonneg M))
  have pk := pack s (fun i => r.total*a i) r.h M (a n-E) (a n+M*M+E)
    r.width (by omega) (by have := mul_self_nonneg M; omega)
    (by
      intro i hi
      obtain ⟨hn, hl, hu⟩ := loc i hi
      have err : |r.old a i - r.total*a i| ≤ E :=
        (Rule.old_deviation g i hs).trans
          (Int.mul_le_mul_of_nonneg_left (upper_span hg i r.h hn) (mass_pos r hs).le)
      rw [abs_le] at err
      omega)
    (by
      intro i hi j _ hij
      have sp := long i hi
      have mono := g.mono.monotone hij
      have := Int.mul_le_mul_of_nonneg_right hs (by omega : 0 ≤ a j-a i)
      linarith)
  apply Int.le_of_mul_le_mul_right _ (show 0 < M by omega)
  apply pk.trans
  unfold Rule.cost
  dsimp [E]
  have := Int.mul_le_mul_of_nonneg_left (show M ≤ M*M by nlinarith) hh.le
  linarith

/-- Strict dilation. Short blocks have separated scaled starts. -/
theorem count_all (g : Greedy r a) (hs : 2 ≤ r.total) {n : ℕ} {M H : ℤ}
    (hm : 1 ≤ M) (hp : 0 ≤ H) (hu : H ≤ M*M)
    (hg : ∀ i, i < n → gap a i ≤ M*M) :
    2*((hits r a n H).card : ℤ) ≤ H + (2*r.mass+2+2*r.cost)*M := by
  let s := hits r a n H
  let p := fun i => a (i+r.h)-a i ≤ M
  have hs' : 1 ≤ r.total := by omega
  have em := Int.mul_pos (mass_pos r hs') (show 0 < M by omega)
  have loc (i) (hi : i ∈ s) := (mem_filter.mp hi).2
  have pk := pack (s.filter p) (fun i => r.total*a i) 1 2
    (a n-r.mass*M) (a n+H+r.mass*M) (by decide) (by decide) (by omega)
    (by
      intro i hi
      obtain ⟨his, sh⟩ := mem_filter.mp hi
      obtain ⟨_, hl, hh⟩ := loc i his
      have err : |r.old a i-r.total*a i| ≤ r.mass*M :=
        (Rule.old_deviation g i hs').trans
          (Int.mul_le_mul_of_nonneg_left sh (mass_pos r hs').le)
      rw [abs_le] at err
      omega)
    (by
      intro i _ j _ hij
      have d := g.mono (show i < j from hij)
      have := Int.mul_le_mul_of_nonneg_right hs (show 0 ≤ a j-a i by omega)
      linarith)
  have big := count_long g hs' hm hg (s.filter fun i => ¬ p i)
    (by
      intro i hi
      obtain ⟨hw, hl, hh⟩ := loc i (mem_filter.mp hi).1
      exact ⟨hw, hl, by omega⟩)
    (fun i hi => le_of_not_ge (mem_filter.mp hi).2)
  change 2*(s.card : ℤ) ≤ _
  have split := congrArg (fun v : ℕ => (v : ℤ)) (card_filter_add_card_filter_not (s := s) p)
  simp only [Nat.cast_add] at split
  simp only [Nat.cast_one, one_mul] at pk
  linarith

end SignedGreedy
