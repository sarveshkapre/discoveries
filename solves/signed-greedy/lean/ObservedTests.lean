import AffineTests
namespace SignedGreedy.Recovery

def coeffs (r : Rule) : Weights := ⟨r.c 0,r.c 1,r.c 2,r.c 3,r.c 4⟩

def test (h : ℕ) (f : ℕ → ℤ) (i : ℕ) (x v : ℤ) : Form :=
  ⟨f i - x, if 1 < h then f (i+1) - x else 0, if 2 < h then f (i+2) - x else 0,
    if 3 < h then f (i+3) - x else 0, if 4 < h then f (i+4) - x else 0, x-v⟩

def forbidden (h : ℕ) (f : ℕ → ℤ) (i j : ℕ) : Form :=
  test h f i (f (i+h)) (f j)

/-- When f n would be the next choice and an intermediate trial x fails,
an old mark equals x, its new mark equals x, or its new mark hits an
earlier term. List all these equalities. -/
def causes (h : ℕ) (f : ℕ → ℤ) (n : ℕ) (x : ℤ) : List Form :=
  (List.range (n-h)).map (fun i => test h f i (f (i+h)) x) ++
    test h f (n-h) x x :: (List.range n).map (fun j => test h f (n-h) x (f j))

structure Fits (h N : ℕ) (f : ℕ → ℤ) (w : Weights) : Prop where
  avoids : ∀ i j, i+h < N → j < N → (forbidden h f i j).val w ≠ 0
  rejects : ∀ n x, h ≤ n → n < N → f (n-1) < x → x < f n →
    ∃ v ∈ causes h f n x, v.val w = 0

variable {r : Rule} {a f : ℕ → ℤ} {N : ℕ}

theorem test_val (hs : r.total = 1) (small : r.h ≤ 5)
    (matchp : ∀ j < N, a j = f j) {i : ℕ} (hi : i+r.h ≤ N) (x v : ℤ) :
    (test r.h f i x v).val (coeffs r) = r.mark a i x - v := by
  have hw := r.width
  have h : r.h = 1 ∨ r.h = 2 ∨ r.h = 3 ∨ r.h = 4 ∨ r.h = 5 := by omega
  rcases h with e|e|e|e|e <;>
    simp [Rule.mark,Rule.total,e,test,Form.val,coeffs,Finset.sum_range_succ] at hs ⊢ <;>
    simp only [matchp _ (by omega : i < N)] <;>
    repeat' first
      | rw [matchp (i+1) (by omega)]
      | rw [matchp (i+2) (by omega)]
      | rw [matchp (i+3) (by omega)]
      | rw [matchp (i+4) (by omega)]
  all_goals linear_combination -x*hs

theorem observed (g : Greedy r a) (hs : r.total = 1) (small : r.h ≤ 5)
    (pref : ∀ j < N, a j = f j) : Fits r.h N f (coeffs r) := by
  constructor
  · intro i j hi hj
    unfold forbidden
    rw [test_val hs small pref hi.le,←pref _ hi,←pref _ hj]
    exact sub_ne_zero.mpr (avoids g i j)
  · intro n x h hn left right
    have pos := r.width
    have inc : n-1+1=n := by omega
    rw [←pref _ hn] at right
    rw [←pref _ (by omega)] at left
    by_contra! none
    have ok : r.Allowed a (n-1) x := by
      rw [Rule.Allowed,inc]
      constructor
      · intro i hi
        have inRange : i < n-r.h := by omega
        have bad := none (test r.h f i (f (i+r.h)) x)
          (List.mem_append.mpr (.inl (List.mem_map.mpr
            ⟨i,List.mem_range.mpr inRange,rfl⟩)))
        rw [test_val hs small pref (by omega),←pref _ (by omega)] at bad
        exact sub_ne_zero.mp bad
      · intro _
        constructor
        · have bad := none (test r.h f (n-r.h) x x)
            (List.mem_append.mpr (.inr List.mem_cons_self))
          rw [test_val hs small pref (by omega)] at bad
          exact sub_ne_zero.mp bad
        · intro j hj
          have bad := none (test r.h f (n-r.h) x (f j))
            (List.mem_append.mpr (.inr (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩))))
          rw [test_val hs small pref (by omega),←pref _ (by omega)] at bad
          exact sub_ne_zero.mp bad
    have step := g.least _ _ left ok
    rw [inc] at step
    omega

end SignedGreedy.Recovery
