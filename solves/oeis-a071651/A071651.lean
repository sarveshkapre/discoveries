import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith

/-!
# The endpoints of the Catalan blocks in A071651 and A071653

Work in the original size-then-lexicographic order on balanced words.
The two extremal trees are combs. Their arithmetic codes bracket the
cut between size at most n and height at least n+1.
-/

namespace CatalanEdges

open BinaryTree Finset

abbrev Plane := BinaryTree Unit

/-- The most significant digit is first. A node is 1, its left word,
    0, and its right word. -/
def bits : Plane → List ℕ
  | .nil => []
  | .node _ l r => 1 :: (bits l ++ 0 :: bits r)

def right : ℕ → Plane
  | 0 => .nil
  | n + 1 => .node () .nil (right n)

def left : ℕ → Plane
  | 0 => .nil
  | n + 1 => .node () (left n) .nil

@[simp] theorem right_size (n : ℕ) : (right n).numNodes = n := by
  induction n <;> simp [right, *]

@[simp] theorem left_size (n : ℕ) : (left n).numNodes = n := by
  induction n <;> simp [left, *]

@[simp] theorem right_height (n : ℕ) : (right n).height = n := by
  induction n <;> simp [right, *]

@[simp] theorem left_height (n : ℕ) : (left n).height = n := by
  induction n <;> simp [left, *]

theorem least (t : Plane) : t = right t.numNodes ∨ bits (right t.numNodes) < bits t := by
  induction t with
  | nil => exact .inl rfl
  | node _ l r _ ih =>
    cases l with
    | nil =>
      simp only [numNodes, zero_add, right, bits, List.nil_append]
      rcases ih with h | h
      · exact .inl (congrArg (fun u => node () nil u) h)
      · exact .inr (.cons (.cons h))
    | node _ x y =>
      right
      simp only [numNodes, right, bits, List.nil_append, List.cons_append]
      exact .cons (.rel (by decide))

private theorem before_longer (t : Plane) (n : ℕ) (h : t.numNodes < n)
    (u v : List ℕ) : bits t ++ 0 :: u < bits (left n) ++ v := by
  induction t generalizing n u v with
  | nil =>
    cases n with
    | zero => simp at h
    | succ n => exact .rel (by decide)
  | node _ l r ih _ =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [numNodes] at h
      simp only [left, bits, List.cons_append, List.append_assoc]
      exact .cons (ih n (by omega) _ _)

theorem greatest (t : Plane) (v : List ℕ) :
    t = left t.numNodes ∨ bits t ++ v < bits (left t.numNodes) ++ v := by
  induction t generalizing v with
  | nil => exact .inl rfl
  | node _ l r ih _ =>
    cases r with
    | nil =>
      simp only [numNodes, Nat.add_zero, left]
      rcases ih (0 :: v) with h | h
      · exact .inl (congrArg (fun u => node () u nil) h)
      · right
        simp only [bits, List.cons_append, List.append_assoc, List.nil_append]
        exact .cons h
    | node _ x y =>
      right
      rw [numNodes, left]
      simp only [bits, List.cons_append, List.append_assoc, List.nil_append]
      exact .cons (before_longer l (l.numNodes + (node () x y).numNodes)
        (by simp) _ (0 :: v))

/-- Number of trees strictly below size n. At n+1 this is A014137(n). -/
def offset (n : ℕ) := ∑ i ∈ range n, catalan i

def earlier (t : Plane) := (treesOfNumNodesEq t.numNodes).filter fun u => bits u < bits t

/-- Zero-based position in A014486. -/
def position (t : Plane) := offset t.numNodes + (earlier t).card

theorem offset_succ (n : ℕ) : offset (n + 1) = offset n + catalan n := sum_range_succ _ _

private theorem first (n : ℕ) : position (right n) = offset n := by
  have he : earlier (right n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hm, ht⟩ := mem_filter.mp hu
    have hs := mem_treesOfNumNodesEq.mp hm
    rw [right_size] at hs
    rcases least u with h | h <;> rw [hs] at h
    · exact lt_irrefl _ (h ▸ ht)
    · exact h.not_ge ht.le
  simp [position, he]

private theorem last (n : ℕ) : position (left n) + 1 = offset (n + 1) := by
  have he : earlier (left n) = (treesOfNumNodesEq n).erase (left n) := by
    ext u
    simp only [earlier, mem_filter, mem_treesOfNumNodesEq, left_size, mem_erase]
    constructor
    · rintro ⟨hs, h⟩
      exact ⟨ne_of_apply_ne bits h.ne, hs⟩
    · rintro ⟨hne, hs⟩
      rcases greatest u [] with h | h <;> rw [hs] at h
      · exact False.elim (hne h)
      · exact ⟨hs, by simpa using h⟩
  unfold position
  rw [he, left_size, add_assoc, card_erase_add_one (mem_treesOfNumNodesEq.mpr (left_size n)),
    treesOfNumNodesEq_card_eq_catalan, offset_succ]

private theorem bounds (t : Plane) :
    offset t.numNodes ≤ position t ∧ position t < offset (t.numNodes + 1) := by
  have he : earlier t ⊂ treesOfNumNodesEq t.numNodes := by
    refine ⟨filter_subset _ _, fun h => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (h (mem_treesOfNumNodesEq_numNodes t))).2
  have hc := card_lt_card he
  rw [treesOfNumNodesEq_card_eq_catalan] at hc
  rw [offset_succ, position]
  omega

private theorem block {t : Plane} {n : ℕ} (h₀ : offset n ≤ position t)
    (h₁ : position t < offset (n + 1)) : t.numNodes = n := by
  have ho : StrictMono offset := strictMono_nat_of_lt_succ fun i => by
    have h := bounds (left i)
    rw [left_size] at h
    exact h.1.trans_lt h.2
  have h := bounds t
  have := ho.lt_iff_lt.mp (h₀.trans_lt h.2)
  have := ho.lt_iff_lt.mp (h.1.trans_lt h₁)
  omega

theorem at_first (t : Plane) (n : ℕ) : position t = offset n ↔ t = right n := by
  refine ⟨fun h => ?_, by rintro rfl; exact first n⟩
  have hn := bounds (right n)
  rw [first, right_size] at hn
  have hs := block h.ge (h.trans_lt hn.2)
  rcases least t with ht | ht <;> rw [hs] at ht
  · exact ht
  have hpos : 0 < (earlier t).card := card_pos.mpr
    ⟨right n, mem_filter.mpr ⟨mem_treesOfNumNodesEq.mpr ((right_size n).trans hs.symm), ht⟩⟩
  rw [position, hs] at h
  omega

theorem at_last (t : Plane) (n : ℕ) : position t + 1 = offset (n + 1) ↔ t = left n := by
  refine ⟨fun h => ?_, by rintro rfl; exact last n⟩
  have he : position t = position (left n) := Nat.add_right_cancel (h.trans (last n).symm)
  have hn := bounds (left n)
  rw [left_size, ← he] at hn
  have hs := block hn.1 hn.2
  rcases greatest t [] with ht | ht <;> rw [hs] at ht
  · exact ht
  simp only [List.append_nil] at ht
  have hlt : earlier t ⊂ earlier (left n) := by
    constructor
    · intro u hu
      obtain ⟨hm, h'⟩ := mem_filter.mp hu
      rw [hs] at hm
      exact mem_filter.mpr ⟨by simpa using hm, h'.trans ht⟩
    · intro hl
      have hm : t ∈ earlier (left n) :=
        mem_filter.mpr ⟨mem_treesOfNumNodesEq.mpr (by simpa using hs), ht⟩
      exact lt_irrefl _ (mem_filter.mp (hl hm)).2
  have := card_lt_card hlt
  rw [position, position, hs, left_size] at he
  omega

/-! ## Arithmetic codes -/

/-- Triangular numbers and A006894 extended by a zero at index zero. -/
def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + n + 1

def tower : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri (tower n) + 1

theorem double_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri]
    nlinarith

/-- The reflected code (true) is A071651, the ordinary code (false)
    is A071653. In each case the empty tree has rank zero. -/
def code (reflect : Bool) : Plane → ℕ
  | .nil => 0
  | .node _ l r => tri (code reflect l + code reflect r) +
      (if reflect then code reflect l else code reflect r) + 1

theorem right_codes (n : ℕ) :
    code true (right n) = tower n ∧ code false (right n) + 1 = tower (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [right]
    simp only [code, zero_add, add_zero, if_true, Bool.false_eq_true, if_false]
    constructor
    · rw [ih.1, tower]
    · rw [tower, ← ih.2, tri]

theorem left_codes (n : ℕ) :
    code true (left n) + 1 = tower (n + 1) ∧ code false (left n) = tower n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [left]
    simp only [code, add_zero, if_true, Bool.false_eq_true, if_false]
    constructor
    · rw [tower, ← ih.1, tri]
    · rw [ih.2, tower]

/-- Exact rank pairs on the two sides of each Catalan boundary.
    The first component uses the reflected pairing. -/
theorem karttunen (n : ℕ) :
    (∃ t, position t + 1 = offset (n + 1)) ∧
    (∃ t, position t = offset (n + 1)) ∧
    (∀ t, position t + 1 = offset (n + 1) →
      code true t + 1 = tower (n + 1) ∧ code false t = tower n) ∧
    (∀ t, position t = offset (n + 1) →
      code true t = tower (n + 1) ∧ code false t + 1 = tower (n + 2)) := by
  refine ⟨⟨left n, last n⟩, ⟨right (n + 1), first _⟩, ?_, ?_⟩
  · intro t ht
    rw [(at_last t n).mp ht]
    exact left_codes n
  · intro t ht
    rw [(at_first t (n + 1)).mp ht]
    exact right_codes (n + 1)

/-! ## Sharp bounds on arbitrary trees -/

private theorem tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [show tri (i + 1) = tri i + i + 1 from rfl]
  omega

private theorem grow (x d : ℕ) : tri x + d ≤ tri (x + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := tri_strict (Nat.lt_succ_self (x + d))
    exact Nat.succ_le_of_lt (ih.trans_lt this)

private theorem super (n m : ℕ) :
    tower (n + 1) + tower (m + 1) ≤ tower (n + m + 1) + 1 := by
  induction n with
  | zero =>
    rw [Nat.zero_add m]
    have : tower (0 + 1) = 1 := rfl
    omega
  | succ n ih =>
    have hh : 0 < tower (m + 1) := by rw [tower]; omega
    have h := (grow (tower (n + 1)) (tower (m + 1) - 1)).trans
      (tri_strict.monotone (by omega : tower (n + 1) + (tower (m + 1) - 1) ≤ tower (n + m + 1)))
    rw [Nat.succ_add n m, tower, show tower (n + m + 1 + 1) = tri (tower (n + m + 1)) + 1 from rfl]
    omega

theorem tower_strict : StrictMono tower := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := grow 0 (tower n)
  rw [tri, Nat.zero_add] at h
  rw [tower]
  omega

/-- The lower endpoint is attained by a comb of the given height.
    The integer just below the upper endpoint is attained by the
    opposite comb of the given size. -/
theorem sharp_bounds (reflect : Bool) (t : Plane) :
    tower t.height ≤ code reflect t ∧ code reflect t < tower (t.numNodes + 1) := by
  induction t with
  | nil => exact ⟨le_rfl, Nat.zero_lt_succ _⟩
  | node _ l r hl hr =>
    have hlo : tower (max l.height r.height) ≤ code reflect l + code reflect r := by
      rcases le_total l.height r.height with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have hhi : code reflect l + code reflect r + 1 ≤ tower (l.numNodes + r.numNodes + 1) := by
      have := super l.numNodes r.numNodes
      omega
    rw [height, numNodes, code, tower, show tower (l.numNodes + r.numNodes + 1 + 1) =
        tri (tower (l.numNodes + r.numNodes + 1)) + 1 from rfl]
    have hl' := tri_strict.monotone hlo
    have hr' := tri_strict.monotone hhi
    rw [tri] at hr'
    split <;> omega

/-- No arithmetic code from size at most n can reach one of height
    at least n+1. The two extremal codes are consecutive. -/
theorem separation (reflect : Bool) (t u : Plane) (h : t.numNodes < u.height) :
    code reflect t < code reflect u :=
  (sharp_bounds reflect t).2.trans_le
    ((tower_strict.monotone h).trans (sharp_bounds reflect u).1)

end CatalanEdges
