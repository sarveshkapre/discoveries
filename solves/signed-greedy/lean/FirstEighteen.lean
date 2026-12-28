import Disjunction

namespace SignedGreedy.Recovery
open SignedGreedy.Recovery.Tree

def sample : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 7
  | 6 => 8
  | 7 => 9
  | 8 => 11
  | 9 => 15
  | 10 => 16
  | 11 => 18
  | 12 => 19
  | 13 => 20
  | 14 => 22
  | 15 => 25
  | 16 => 26
  | 17 => 28
  | _ => 0

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def tree1 : Tree :=
  node 5 6 [hit 1 5, hit 0 4, hit 0 3, hit 0 2, hit 0 1, hit 5 2, hit 3 0, hit 2 0, hit 1 0, hit 0 0]

private theorem pass1 : verify 1 18 sample impossible 6 [] tree1 = true := by decide +kernel

private def tree2 : Tree :=
  node 5 6 [hit 1 5, hit 0 4, hit 0 3, hit 0 2, hit 5 3, hit 2 0, hit 1 0, hit 0 0, hit 0 1]

private theorem pass2 : verify 2 18 sample impossible 6 [] tree2 = true := by decide +kernel

private def tree3 : Tree :=
  node 5 6 [hit 1 5, hit 0 4, hit 0 3,
  node 9 12 [clash, clash, hit 5 10,
  node 9 13 [clash, clash, hit 11 17, clash, hit 14 11, hit 2 7, hit 5 1, hit 8 2, hit 4 4, hit 4 3, hit 4 2, hit 4 1, hit 10 8, hit 11 6, hit 10 7, hit 6 0],
  node 9 13 [clash, clash, hit 6 12, hit 14 10, clash, hit 2 7, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  hit 2 6, hit 3 6, hit 9 6, hit 9 7,
  node 9 13 [clash, clash, hit 10 2, clash, hit 7 6, hit 2 7, hit 2 8, hit 5 2, hit 4 4, hit 2 0, hit 2 1, hit 2 2, hit 2 4, hit 6 11, hit 2 5, hit 2 7],
  hit 9 8, hit 3 0, hit 3 2, hit 3 3, hit 3 4, hit 3 5],
  hit 1 0, hit 0 0, hit 0 1, hit 0 2]

private theorem pass3 : verify 3 18 sample impossible 6 [] tree3 = true := by decide +kernel

private def tree4 : Tree :=
  node 5 6 [node 9 14 [clash,
  node 8 10 [clash, clash,
  node 9 12 [clash, clash, clash, hit 6 14, hit 6 13, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 9 12 [clash, clash, hit 6 16, clash, hit 6 13, hit 2 6, hit 4 15, hit 12 4, hit 8 15, hit 4 14, hit 2 0, hit 2 2, hit 2 3, hit 2 4, hit 2 5],
  hit 10 17, hit 4 6, hit 4 7,
  node 9 12 [clash, clash, hit 6 16, hit 6 14, clash, hit 2 6, hit 3 15, hit 12 12, hit 11 17, hit 3 14, hit 2 0, hit 2 2, hit 2 3, hit 2 4, hit 2 5],
  hit 4 8,
  node 9 13 [clash, clash, hit 3 5, hit 2 5, clash, hit 2 1, hit 5 9, hit 5 10, hit 3 17, hit 5 11, hit 3 16, hit 11 15, hit 5 14, hit 3 14, hit 3 13],
  hit 10 15, hit 4 9, hit 4 10],
  node 9 12 [clash,
  node 8 10 [clash, clash, clash, hit 4 6, hit 3 2, hit 7 12, hit 3 8, hit 4 6, hit 3 7, hit 3 6, hit 6 17, hit 3 4, hit 3 3], clash, hit 7 12, hit 6 17, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  hit 9 15, hit 10 15, hit 11 15,
  node 9 13 [clash, hit 5 5,
  node 9 12 [clash, clash, clash, hit 4 5, hit 3 5, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 8 10 [clash, hit 4 17, hit 4 7, clash, hit 10 7, hit 8 13, hit 13 4, hit 8 14, hit 7 1, hit 7 3, hit 7 6, hit 2 15, hit 8 17],
  node 8 10 [clash, hit 3 17, hit 3 7, hit 1 0, hit 3 17, hit 1 12, hit 1 11, hit 5 8, hit 1 10, hit 1 9, hit 5 5, hit 12 4, hit 1 8],
  node 8 10 [clash, clash, clash, hit 4 0, hit 10 7, hit 3 14, hit 8 4, hit 3 13, hit 3 12, hit 3 11, hit 3 10, hit 3 9, hit 7 10],
  hit 1 5,
  node 8 10 [clash, clash, clash, hit 12 5, hit 4 7, hit 10 8, hit 4 0, hit 4 1, hit 4 2, hit 4 3, hit 6 3, hit 3 16, hit 3 15],
  hit 1 4, hit 1 3, hit 1 2, hit 1 0, hit 2 8,
  node 9 12 [clash, clash, clash, hit 4 5, hit 3 5, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 8 10 [clash, clash, clash, hit 4 4, hit 3 9, hit 10 1, hit 8 0, hit 3 14, hit 8 5, hit 3 13, hit 3 11, hit 7 16, hit 3 10]],
  node 9 13 [clash, hit 5 6,
  node 9 12 [clash, clash, clash, hit 4 5, hit 3 5, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 8 10 [clash, hit 5 4, hit 1 0, clash, hit 2 13, hit 8 12, hit 8 13, hit 7 0, hit 7 2, hit 7 4, hit 2 16, hit 7 8, hit 2 14],
  node 9 12 [clash, hit 5 5, hit 3 5, hit 2 5, clash, hit 1 1, hit 3 14, hit 1 5, hit 3 13, hit 3 12, hit 2 0, hit 2 2, hit 1 3, hit 2 4, hit 2 5],
  hit 2 13, hit 1 6, hit 1 5, hit 5 0, hit 1 4, hit 1 3, hit 1 1, hit 1 0,
  node 8 10 [clash, clash, clash, hit 6 16, hit 4 2, hit 3 16, hit 3 15, hit 10 5, hit 8 1, hit 3 14, hit 3 13, hit 3 12, hit 3 11],
  hit 2 10],
  node 9 13 [clash, hit 5 7,
  node 9 12 [clash, clash, clash, hit 4 5, hit 3 5, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 8 10 [clash, hit 4 16, hit 4 7, clash, hit 2 12, hit 8 11, hit 8 12, hit 7 1, hit 7 3, hit 8 14, hit 2 15, hit 8 15, hit 8 16],
  node 9 12 [clash, hit 5 6, hit 3 5, hit 1 2, clash, hit 2 6, hit 1 6, hit 12 10, hit 1 5, hit 3 12, hit 2 0, hit 1 4, hit 2 3, hit 1 3, hit 1 2],
  hit 2 12, hit 1 7, hit 1 6, hit 1 5, hit 2 0, hit 1 4, hit 1 2, hit 1 1, hit 1 0, hit 2 9],
  hit 11 9, hit 11 10, hit 11 11, hit 11 12, hit 11 13, hit 11 14],
  hit 0 4,
  node 9 14 [clash,
  node 8 10 [clash, clash,
  node 9 12 [clash, clash, clash, hit 13 12, hit 8 2, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 9 12 [clash, clash, hit 7 8, clash,
  node 11 17 [clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  hit 2 6, hit 4 0, hit 6 1, hit 6 4, hit 6 6, hit 2 0, hit 2 2, hit 2 3, hit 2 4, hit 2 5],
  node 9 13 [clash, clash, hit 6 7, hit 5 9, clash, hit 8 14, hit 3 0, hit 5 17, hit 7 9, hit 9 7, hit 7 7, hit 7 2, hit 9 4, hit 8 11, hit 8 13],
  hit 10 15, hit 4 9, hit 4 10, hit 10 17, hit 4 11, hit 4 13,
  node 9 12 [clash, clash, hit 6 7, hit 5 11, clash, hit 2 6, hit 9 0, hit 8 11, hit 8 12, hit 8 13, hit 2 0, hit 2 2, hit 2 3, hit 2 4, hit 2 5],
  hit 4 14],
  node 9 12 [clash,
  node 9 13 [clash, clash, clash, hit 7 9, hit 8 10, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash], clash, hit 13 9, hit 6 14, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  hit 9 15, hit 10 15, hit 11 15,
  node 9 12 [clash,
  node 9 13 [clash, clash, clash, hit 4 13, hit 3 13, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 9 13 [clash, clash, clash, hit 13 11, hit 12 11, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 8 10 [clash, hit 10 17, hit 13 12, clash, hit 8 0, hit 1 2, hit 1 3, hit 1 4, hit 4 7, hit 1 5, hit 1 7, hit 10 17, hit 1 8],
  node 9 13 [clash,
  node 8 10 [clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  hit 6 13, hit 1 6, clash, hit 12 17, hit 1 0, hit 9 6, hit 2 0, hit 2 2, hit 2 4, hit 2 7, hit 2 8, hit 6 13, hit 6 17],
  hit 2 6, hit 1 0,
  node 9 13 [clash, clash, clash, hit 6 4, hit 9 6, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 8 10 [clash, clash, clash, hit 6 4, hit 4 7, hit 3 7, hit 3 6, hit 3 5, hit 4 2, hit 3 4, hit 3 2, hit 3 1, hit 3 0],
  node 8 10 [clash, clash, clash, hit 6 6, hit 7 1, hit 7 13, hit 7 11, hit 7 10, hit 8 6, hit 8 8, hit 7 6, hit 8 13, hit 7 3],
  hit 2 0, hit 2 2, hit 2 3, hit 2 4, hit 2 5],
  node 9 12 [clash,
  node 8 10 [clash, clash, clash, hit 4 14, hit 3 8, hit 3 13, hit 3 12, hit 3 11, hit 4 9, hit 3 10, hit 4 11, hit 4 12, hit 4 13],
  node 8 10 [clash, clash, clash, hit 7 8, hit 4 2, hit 3 1, hit 3 0, hit 9 8, hit 8 13, hit 9 7, hit 9 5, hit 4 0, hit 4 1],
  node 8 10 [clash, hit 4 10, hit 13 12, clash, hit 4 14, hit 1 3, hit 1 4, hit 4 6, hit 1 5, hit 1 6, hit 4 10, hit 1 8, hit 4 13],
  node 8 10 [clash, hit 3 10,
  node 11 17 [clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  hit 1 5, hit 1 2, hit 3 13, hit 1 8, hit 3 10, hit 1 7, hit 1 6, hit 3 6, hit 1 4, hit 1 3],
  hit 2 6,
  node 9 13 [clash, clash, clash, hit 6 1, hit 7 1, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  hit 1 0,
  node 9 13 [clash, clash, clash, hit 6 6, hit 9 5, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  hit 5 0, hit 2 0, hit 2 2, hit 2 3, hit 2 4, hit 2 5],
  node 9 13 [clash, hit 5 9,
  node 9 12 [clash, clash, clash, hit 13 10, hit 6 13, clash, clash, clash, clash, clash, clash, clash, clash, clash, clash],
  node 8 10 [clash, hit 10 15, hit 7 12, clash, hit 1 9, hit 5 6, hit 1 5, hit 1 6, hit 1 7, hit 10 15, hit 4 11, hit 4 13, hit 4 14],
  node 8 10 [clash, hit 9 15, hit 12 10, hit 1 6, hit 1 3, hit 3 13, hit 3 11, hit 1 8, hit 9 15, hit 1 7, hit 1 5, hit 5 6, hit 1 4],
  hit 2 12, hit 1 2, hit 1 1, hit 1 0, hit 2 0, hit 2 2, hit 2 5, hit 2 7, hit 2 8, hit 2 9],
  hit 11 9, hit 11 10, hit 11 11, hit 11 12, hit 11 13, hit 11 14],
  hit 0 0, hit 0 1, hit 0 2, hit 0 3]

private theorem pass4 : verify 4 18 sample impossible 6 [] tree4 = true := by decide +kernel

/-- No signed sum-one rule of length at most five can agree with this list.
There is no height limit and the first coefficient may even vanish. -/
theorem required_length {r : Rule} {a : ℕ → ℤ} (g : Greedy r a) (hs : r.total = 1)
    (prefix_eq : ∀ i < 18, a i = sample i) : 5 ≤ r.h := by
  by_contra! short
  have fit := observed g hs (by omega) prefix_eq
  have w := r.width
  have alt : r.h = 1 ∨ r.h = 2 ∨ r.h = 3 ∨ r.h = 4 := by omega
  rcases alt with e|e|e|e <;> rw [e] at fit
  · exact excludes fit pass1
  · exact excludes fit pass2
  · exact excludes fit pass3
  · exact excludes fit pass4

end SignedGreedy.Recovery
