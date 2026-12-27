import Rule
namespace SignedGreedy.Six

def rule : Rule where
  h := 5
  c := fun i => match i with
    | 0 => -15
    | 1 => 13
    | 2 => 2
    | 3 => 16
    | _ => -12
  u := -3
  width := by decide
  last := by decide

theorem sum_one : rule.total = 1 := by
  simp [Rule.total, rule, Finset.sum_range_succ]

theorem mark_eq (a : ℕ → ℤ) (i : ℕ) (x : ℤ) :
    rule.mark a i x = -15*a i + 13*a (i+1) + 2*a (i+2) +
      16*a (i+3) - 12*a (i+4) - 3*x := by
  simp [Rule.mark, rule, Finset.sum_range_succ]
  ring

end SignedGreedy.Six
