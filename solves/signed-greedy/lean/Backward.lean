import Residue

/-!
For a sum-one rule, summation by parts controls the displacement of a trial
mark from the first choice in its block. Once this mark is past that choice,
only a short list of earlier terms can obstruct the trial. Counting the other
obstructions gives bounded gaps when the final coefficient exceeds the total
backward displacement contributed by unit gaps.
-/

open Finset
namespace SignedGreedy

/-- Sum of the earlier coefficients through index k, inclusive.
Only indices strictly before the final coefficient are used. -/
def Rule.partialSum (r : Rule) (k : ℕ) : ℤ := ∑ j ∈ range (k+1), r.c j

/-- Sum of the positive contributions to backward motion from the first
term of the trial block, per unit bound on each preceding gap. -/
def Rule.backCost (r : Rule) : ℤ :=
  ∑ k ∈ range (r.h-1), max (r.partialSum k - 1) 0

variable {r : Rule} {a : ℕ → ℤ}

private theorem prefix_parts (r : Rule) (a : ℕ → ℤ) (i m : ℕ) :
    (∑ j ∈ range (m+1), r.c j * a (i+j)) =
      r.partialSum m * a (i+m) - ∑ k ∈ range m, r.partialSum k * gap a (i+k) := by
  induction m with
  | zero => simp [Rule.partialSum]
  | succ m ih =>
    have add : r.partialSum (m+1) = r.partialSum m + r.c (m+1) :=
      sum_range_succ r.c (m+1)
    rw [sum_range_succ, ih, sum_range_succ, add, gap, ← Nat.add_assoc]
    ring

/-- The prospective mark in terms of the preceding gaps in chronological
order and the proposed final gap. No assumptions on the entries are needed. -/
theorem mark_by_parts (hs : r.total = 1) (i : ℕ) (x : ℤ) :
    r.mark a i x = a (i+(r.h-1)) + r.u*(x-a (i+(r.h-1))) -
      ∑ k ∈ range (r.h-1), r.partialSum k * gap a (i+k) := by
  have w : r.h-1+1 = r.h := Nat.sub_add_cancel r.width
  have h := prefix_parts r a i (r.h-1)
  rw [w] at h
  have total : r.partialSum (r.h-1) + r.u = 1 := by
    rw [Rule.partialSum, w]
    exact hs
  rw [Rule.mark, h]
  linear_combination a (i+(r.h-1)) * total

/-- The trial mark is bounded below relative to the first term of the
block. G bounds only the earlier gaps, independently of the proposed x. -/
theorem mark_lower_of_backward (g : Greedy r a) (hs : r.total = 1)
    {n : ℕ} {G : ℤ} (hg : ∀ i, n+1-r.h ≤ i → i < n → gap a i ≤ G)
    (hw : r.h ≤ n+1) (x : ℤ) :
    a (n+1-r.h) + r.u * (x-a n) - r.backCost * G ≤ r.mark a (n+1-r.h) x := by
  let i := n+1-r.h
  have endpt : i + (r.h-1) = n := by have := r.width; unfold i; omega
  have span : (∑ k ∈ range (r.h-1), gap a (i+k)) = a n - a i := by
    simpa only [gap, ← Nat.add_assoc, endpt, Nat.add_zero] using
      sum_range_sub (fun k => a (i+k)) (r.h-1)
  have bound : (∑ k ∈ range (r.h-1), r.partialSum k * gap a (i+k)) ≤
      (a n - a i) + r.backCost * G := by
    rw [← span, Rule.backCost, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have lt := mem_range.mp hk
    have pos : 0 ≤ gap a (i+k) := sub_nonneg.mpr (g.step _).le
    have m := Int.mul_le_mul_of_nonneg_right (le_max_left (r.partialSum k - 1) 0) pos
    have d := Int.mul_le_mul_of_nonneg_left (hg (i+k) (by unfold i; omega) (by omega))
      (le_max_right (r.partialSum k - 1) 0)
    linarith
  change a i + r.u * (x-a n) - r.backCost * G ≤ r.mark a i x
  rw [mark_by_parts hs, endpt]
  linarith

/-- A run of rejected trials far enough beyond the endpoint has only
three kinds of obstructions when each new mark is past the first of
the last L choices. At most cost * M of the trials can be old marks,
at most L can mark recent choices, and at most one can mark itself. -/
theorem count_after {L : ℕ} (g : Greedy r a) (hs : r.total = 1)
    {n : ℕ} {M l u : ℤ} (hm : 1 ≤ M) (hg : ∀ i, i < n → gap a i ≤ M*M)
    (hl : a n + r.mass*M ≤ l) (hu : u ≤ a n + M*M) (fail : u < a (n+1))
    (high : ∀ x : ℤ, l < x → x ≤ u → r.h ≤ n+1 →
      a (n+1-L) < r.mark a (n+1-r.h) x) :
    u-l ≤ r.cost*M + L + 1 := by
  have mp : 0 < M := by omega
  have wp := mass_pos r hs.ge
  have past : a n < l := by have := Int.mul_pos wp mp; omega
  let s := (range n).filter fun i => i+r.h ≤ n ∧ l < r.old a i ∧ r.old a i ≤ u
  have long (i) (hi : i ∈ s) : M ≤ a (i+r.h)-a i := by
    obtain ⟨hn, hlo, _⟩ := (mem_filter.mp hi).2
    have before := g.mono.monotone (show i ≤ n by omega)
    have err := Rule.old_deviation g i hs.ge
    rw [abs_le, hs, one_mul] at err
    apply Int.le_of_mul_le_mul_left _ wp
    unfold Rule.mass at hl ⊢
    rw [hs] at hl ⊢
    linarith [err.2]
  have bound := count_long g hs.ge hm hg s
    (by
      intro i hi
      obtain ⟨hn, hlo, hhi⟩ := (mem_filter.mp hi).2
      exact ⟨hn, by omega, by omega⟩) long
  let old := s.image (r.old a)
  let f := r.mark a (n+1-r.h)
  let recent := (range L).image fun j => a (n+1-L+j)
  let bad := (Ioc l u).filter fun x => f x ∈ recent
  let self := (Ioc l u).filter fun x => r.h ≤ n+1 ∧ f x = x
  have fewOld : old.card ≤ s.card := card_image_le
  have fewBad : bad.card ≤ L := by
    have le : bad.card ≤ recent.card := by
      apply card_le_card_of_injOn f
      · exact fun x hx => (mem_filter.mp hx).2
      · intro x _ y _ eq
        simp only [f, Rule.mark, add_right_inj] at eq
        exact mul_left_cancel₀ r.last eq
    exact le.trans (card_image_le.trans (card_range _).le)
  have one : self.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hw, ex⟩ := (mem_filter.mp hx).2
    exact unique_self g hw ex (mem_filter.mp hy).2.2
  have sub : Ioc l u ⊆ (old ∪ bad) ∪ self := by
    intro x hx
    obtain ⟨lo, up⟩ := mem_Ioc.mp hx
    by_contra notin
    simp only [mem_union, not_or] at notin
    apply (not_le_of_gt (up.trans_lt fail))
    apply g.least n x (past.trans lo)
    refine ⟨?_, fun hw => ⟨?_, ?_⟩⟩
    · intro i hi eq
      have := r.width
      apply notin.1.1
      exact mem_image.mpr ⟨i, mem_filter.mpr
        ⟨mem_range.mpr (by omega), hi, eq.symm ▸ lo, eq.symm ▸ up⟩, eq⟩
    · intro eq
      exact notin.2 (mem_filter.mpr ⟨hx, hw, eq⟩)
    · intro j hj eq
      have start : n+1-L < j :=
        g.mono.lt_iff_lt.mp ((high x lo up hw).trans_eq eq)
      apply notin.1.2
      refine mem_filter.mpr ⟨hx, mem_image.mpr
        ⟨j-(n+1-L), mem_range.mpr (by omega), ?_⟩⟩
      rw [Nat.add_sub_of_le start.le]
      exact eq.symm
  have card := (card_le_card sub).trans (card_union_le _ _)
  have split := card_union_le old bad
  by_cases lu : l ≤ u
  · have := Int.card_Ioc_of_le l u lu
    omega
  · omega

/-- If the final coefficient exceeds the total backward cost, all gaps
are bounded. The last (cost + 1) * M trials of a hypothetical larger
gap leave too few possible obstructions, uniformly in the prefix. -/
theorem bounded_of_backward (g : Greedy r a) (hs : r.total = 1)
    (hn : r.backCost < r.u) : ∃ G : ℤ, ∀ n, gap a n ≤ G := by
  have nonneg : 0 ≤ r.backCost :=
    sum_nonneg fun _ _ => le_max_right _ _
  have pos : 1 ≤ r.u := by omega
  have cp := cost_pos r hs.ge
  have wp := mass_pos r hs.ge
  let M := r.mass + r.u * (r.cost+1) + r.h + 2
  have large : r.cost+1 ≤ r.u * (r.cost+1) := by
    simpa only [one_mul] using
      Int.mul_le_mul_of_nonneg_right pos (show 0 ≤ r.cost+1 by omega)
  have hm : 1 ≤ M := by unfold M; omega
  have room : r.h + (1 : ℤ) < M := by unfold M; omega
  have mass : r.mass + (r.cost+1) ≤ M := by unfold M; omega
  have slope : r.u * (r.cost+1) ≤ M := by unfold M; omega
  refine ⟨M*M, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! big
    let u := a n + M*M
    let l := u - (r.cost+1)*M
    have hl : a n + r.mass*M ≤ l := by
      unfold l u
      linarith [Int.mul_le_mul_of_nonneg_right mass (show 0 ≤ M by omega)]
    have fail : u < a (n+1) := by unfold u; unfold gap at big; omega
    have high (x : ℤ) (lo : l < x) (_ : x ≤ u) (hw : r.h ≤ n+1) :
        a (n+1-r.h) < r.mark a (n+1-r.h) x := by
      apply lt_of_lt_of_le _ (mark_lower_of_backward g hs (fun i _ hi => ih i hi) hw x)
      have cost := Int.mul_le_mul_of_nonneg_right
        (show r.backCost + 1 ≤ r.u by omega) (mul_self_nonneg M)
      have short := Int.mul_le_mul_of_nonneg_right slope (show 0 ≤ M by omega)
      have move := Int.mul_lt_mul_of_pos_left lo (show 0 < r.u by omega)
      unfold l u at move
      linarith
    have bound := count_after (L := r.h) g hs hm ih hl le_rfl fail high
    unfold l at bound
    linarith

/-- Periodicity for every surviving sum-one rule whose backward cost
is strictly less than its positive final coefficient. -/
theorem periodic_of_backward (g : Greedy r a) (hs : r.total = 1)
    (hn : r.backCost < r.u) : PeriodicGaps a := by
  obtain ⟨_, hg⟩ := bounded_of_backward g hs hn
  exact periodic_of_bounded g hs hg

end SignedGreedy
