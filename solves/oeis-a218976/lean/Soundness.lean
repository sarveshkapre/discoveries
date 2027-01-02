import Arithmetic

/-!
# The interval checker is sound

For an aligned block, differentiate the denominators whose floor is
constant from those still bounded by a slope. We pay for the change of
argument from the upper endpoint to k using the low base-five digits.
-/

namespace StrictFactorial

/-- The digit penalty is minimized independently at each of the two extreme
digits 0 and 4. The recurrence for excess adds these potential losses. -/
theorem excess_bound (j gap r : ℕ) (hr : r < 5^j) :
    scale * ds r + gap * (5^j - 1 - r) ≤ scale * (4*j) + excess j gap := by
  induction j generalizing gap r with
  | zero =>
    have h : r = 0 := by simpa using hr
    simp [h, ds_zero, excess]
  | succ j ih =>
    have hr' : r / 5 < 5^j := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]
      exact hr
    have lower := ih (5 * gap) (r/5) hr'
    have split : 5^(j+1) - 1 - r = 5 * (5^j - 1 - r/5) + (4 - r%5) := by
      rw [pow_succ]
      omega
    have one : scale * (r%5) + gap * (4 - r%5) ≤ 4 * scale + 4 * (gap - scale) := by
      have rem : r%5 + (4 - r%5) = 4 := by omega
      have a := Nat.mul_le_mul_left (r%5) (show scale ≤ scale + (gap - scale) by omega)
      have b := Nat.mul_le_mul_left (4 - r%5) (show gap ≤ scale + (gap - scale) by omega)
      have c := congrArg (fun m => m * (scale + (gap - scale))) rem
      linarith only [a, b, c]
    rw [ds_step r, split, excess]
    linarith only [lower, one]

/-- If the scan succeeds, the returned slope and constant provide a uniform
affine upper bound on the floors over the whole block. -/
theorem scan_sound (lo hi j digits k : ℕ) (h : k ≤ hi)
    (l : List (ℕ × ℕ)) (gap count : ℕ)
    (hw : ∀ p ∈ l, 4 * scale ≤ p.1 * p.2)
    (ok : scan lo hi j digits l gap count = true) :
    ∃ g c, excess j g + scale * (digits + 4 * c) < g * hi + 5 * scale ∧
      g * k + 4 * scale * (count + floorSum l k) ≤
        (gap + (l.map Prod.snd).sum) * k + 4 * scale * c := by
  induction l generalizing gap count with
  | nil =>
    simp only [scan, decide_eq_true_eq] at ok
    exact ⟨gap, count, ok, by simp [floorSum]⟩
  | cons p t ih =>
    obtain ⟨d, z⟩ := p
    have hz : 4 * scale ≤ d * z := hw (d,z) (by simp)
    have ht : ∀ p ∈ t, 4 * scale ≤ p.1 * p.2 := fun p hp => hw p (by simp [hp])
    rw [scan] at ok
    split at ok
    · simp only [decide_eq_true_eq] at ok
      refine ⟨gap, count, ok, ?_⟩
      have linear := lin_all ((d,z) :: t) k hw
      linarith only [linear]
    · dsimp only at ok
      have eq : floorSum ((d,z) :: t) k = k / d + floorSum t k := by simp [floorSum]
      rw [eq, List.map_cons, List.sum_cons]
      simp only
      split at ok
      · obtain ⟨g, c, hg, hc⟩ := ih (gap+z) (count+hi/d) ht ok
        refine ⟨g, c, hg, ?_⟩
        have hd := Nat.mul_le_mul_left (4*scale) (Nat.div_le_div_right (c := d) h)
        linarith only [hc, hd]
      · obtain ⟨g, c, hg, hc⟩ := ih gap count ht ok
        exact ⟨g, c, hg, by linarith only [hc, lin_le d z k hz]⟩

/-- A successful scan covers all suffixes of a fixed prefix. -/
theorem block_sound (j u s : ℕ) (hs : s = ds u) (hu : 10 ≤ u * 5^j)
    (ok : scan (u*5^j-9) (u*5^j+5^j-10) j (s+4*j) weights 25829 0 = true)
    (r : ℕ) (hr : r < 5^j) : Good (u*5^j+r) := by
  let k := u*5^j+r-9
  let hi := u*5^j+5^j-10
  have hk : k ≤ hi := by unfold k hi; omega
  obtain ⟨g, c, he, hlin⟩ := scan_sound _ _ _ _ _ hk weights 25829 0 weights_valid ok
  rw [Nat.add_comm 25829, weight_sum, Nat.zero_add] at hlin
  have hd := excess_bound j g r hr
  have hhi : hi = k + (5^j-1-r) := by unfold hi k; omega
  rw [hhi] at he
  apply strict_test _ (by omega)
  rw [ds_blk j u r hr, ← hs]
  apply Nat.lt_of_mul_lt_mul_left (a := scale)
  change scale * (s + ds r + 4 * floorSum weights k) < scale * (k + 5)
  linarith only [hd, he, hlin]

/-- The five recursive subintervals are disjoint and exhaustive. -/
theorem cover_sound (j u s : ℕ) (ok : cover j u s = true) (hs : s = ds u)
    (r : ℕ) (hr : r < 5^j) (hn : 10 ≤ u*5^j+r) : Good (u*5^j+r) := by
  induction j generalizing u s r with
  | zero => simp [cover] at ok
  | succ j ih =>
    simp only [cover] at ok
    split at ok
    · omega
    split at ok
    · rename_i h
      obtain ⟨hu, hscan⟩ := Bool.and_eq_true_iff.mp h
      exact block_sound (j+1) u s hs (of_decide_eq_true hu) hscan r hr
    simp only [Bool.and_eq_true] at ok
    have child : ∀ b, b < 5 → cover j (5*u+b) (s+b) = true := by
      intro b hb
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := ok
      interval_cases b <;> assumption
    have hp : 0 < 5^j := by positivity
    have hb : r / 5^j < 5 := by
      rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
      exact hr
    have eq : u*5^(j+1)+r = (5*u+r/5^j)*5^j + r%5^j := by
      conv_lhs => rw [← Nat.div_add_mod r (5^j)]
      rw [pow_succ]
      ring
    rw [eq] at hn ⊢
    exact ih _ _ (child _ hb) (by rw [ds_5 _ _ hb, hs, add_comm]) _
      (Nat.mod_lt _ hp) hn

theorem all_good (cert : cover 24 0 0 = true) (n : ℕ) (hn : 10 ≤ n) : Good n := by
  rcases lt_or_ge n (5^24) with h | h
  · simpa using cover_sound 24 0 0 cert ds_zero.symm n h (by simpa using hn)
  · exact tail n h

end StrictFactorial
