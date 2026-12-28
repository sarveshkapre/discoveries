import Residue

/-!
Every nonperiodic surviving sum-one rule needs arbitrarily long
progressions of chosen terms, of step equal to its final coefficient
in absolute value. No limiting argument is needed.
-/
namespace SignedGreedy

variable {r : Rule} {a : ℕ → ℤ}

theorem long_grid (g : Greedy r a) (hs : r.total = 1)
    (bad : ¬ PeriodicGaps a) (L : ℤ) (lp : 0 ≤ L) :
    ∃ z : ℤ, ∀ d : ℤ, 0 ≤ d → d ≤ L → ∃ j, a j = z+|r.u| * d := by
  by_contra! miss
  have many (n : ℕ) (x : ℤ) : ∃ y, x ≤ y ∧ y ≤ x+L ∧
      ∀ j : ℕ, r.mark a (n+1-r.h) y ≠ a j := by
    rcases lt_or_gt_of_ne r.last with neg|pos
    · obtain ⟨d, dl, du, hole⟩ := miss (r.mark a (n+1-r.h) (x+L))
      refine ⟨x+L-d, by omega, by omega, ?_⟩
      intro j eq
      apply hole j
      rw [← eq,abs_of_neg neg]
      unfold Rule.mark
      ring
    · obtain ⟨d, dl, du, hole⟩ := miss (r.mark a (n+1-r.h) x)
      refine ⟨x+d, by omega, by omega, ?_⟩
      intro j eq
      apply hole j
      rw [← eq,abs_of_pos pos]
      unfold Rule.mark
      ring
  have fresh (n : ℕ) (x : ℤ) (_ : a n < x) :
      ∃ y, x ≤ y ∧ y ≤ x+(2*L+1) ∧ Fresh r a n y := by
    obtain ⟨v,lv,hv,mv⟩ := many n x
    obtain ⟨w,lw,hw,mw⟩ := many n (x+L+1)
    by_cases e : r.mark a (n+1-r.h) v = v
    · refine ⟨w,by omega,by omega,fun h => ⟨?_, fun j _ => mw j⟩⟩
      intro f
      have := unique_self g h e f
      omega
    · exact ⟨v,by omega,by omega,fun _ => ⟨e,fun j _ => mv j⟩⟩
  obtain ⟨_,hG⟩ := bounded_of_fresh g hs (B := 2*L+1) (by omega) fresh
  exact bad (periodic_of_bounded g hs hG)

/-- At the left end s of a grid of stride two, the next P choices
stay in the grid interval. A term of the other parity has gap one. -/
theorem grid_steps (g : Greedy r a) (s P : ℕ)
    (grid : ∀ d : ℤ, 0 ≤ d → d ≤ P → ∃ j, a j = a s+2*d) :
    (∀ k : ℕ, k ≤ P → a (s+k) ≤ a s+2*k) ∧
    (∀ k : ℕ, k < P → gap a (s+k) ≤ 2 ∧
      ((a (s+k)-a s)%2 = 1 → gap a (s+k) = 1)) := by
  have step (k : ℕ) (hk : k < P) (bd : a (s+k) ≤ a s+2*k) :
      gap a (s+k) ≤ 2 ∧ ((a (s+k)-a s)%2 = 1 → gap a (s+k) = 1) := by
    have lo := g.mono.monotone (by omega : s ≤ s+k)
    obtain ⟨j,e⟩ := grid ((a (s+k)-a s)/2+1) (by omega) (by omega)
    have lt : s+k < j := g.mono.lt_iff_lt.mp (by omega)
    have := g.mono.monotone (show s+k+1 ≤ j by omega)
    have := g.step (s+k)
    unfold gap
    omega
  have upper (k : ℕ) (hk : k ≤ P) : a (s+k) ≤ a s+2*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      specialize ih (by omega)
      have u := (step k hk ih).1
      unfold gap at u
      rw [← Nat.add_assoc]
      omega
  exact ⟨upper,fun k hk => step k hk (upper k hk.le)⟩

/-- A completed mark based at distance at least D from a grid's ends
stays inside the interval and must have the other parity. -/
theorem grid_marks (g : Greedy r a) (hs : r.total = 1) (hw : r.h ≤ 4)
    (s P D : ℕ) (hd : 8*(r.weight+1) ≤ D)
    (grid : ∀ d : ℤ, 0 ≤ d → d ≤ P → ∃ j, a j = a s+2*d)
    (k : ℕ) (lower : D ≤ k) (upper : k+D ≤ P) :
    |r.old a (s+k)-a (s+k)| ≤ (D : ℤ) ∧ (r.old a (s+k)-a s)%2 = 1 := by
  obtain ⟨bd,jmp⟩ := grid_steps g s P grid
  have wp := r.weight_pos
  have span (j : ℕ) (hj : j ≤ r.h) : a (s+k+j)-a (s+k) ≤ 2*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      have p := (jmp (k+j) (by omega)).1
      unfold gap at p
      rw [← Nat.add_assoc] at p
      rw [← Nat.add_assoc]
      omega
  have ab : |r.old a (s+k)-a (s+k)| ≤ (D : ℤ) := by
    have err := Rule.old_deviation g (s+k) hs.ge
    rw [hs,one_mul] at err
    apply err.trans
    have h := span r.h le_rfl
    have m := Int.mul_le_mul_of_nonneg_left
      (by omega : a (s+k+r.h)-a (s+k) ≤ 8) (by omega : 0 ≤ r.weight+1)
    linarith only [m,hd]
  refine ⟨ab,?_⟩
  by_contra! e
  have lo := g.rise (show s ≤ s+k by omega)
  have hi := bd k (by omega)
  rw [abs_le] at ab
  obtain ⟨j,eq⟩ := grid ((r.old a (s+k)-a s)/2) (by omega) (by omega)
  exact avoids g (s+k) j (by omega)

end SignedGreedy
