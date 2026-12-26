import Online

/-!
# Cutting at the final arrival

Rotation only chooses a representative for the proof. The dealer sees an unordered
collection of reported edges. Equal reports at the same time force the same address.
-/

namespace Seven

-- Every list of the seven arrival times around the cycle has an allowed
-- representative, obtained just by moving the last arrival to the end.
theorem cut (xs : List ℕ) (h : xs.Perm [0, 1, 2, 3, 4, 5, 6]) :
    ∃ p, valid p ∧ xs.IsRotated (p ++ [6]) := by
  obtain ⟨a, b, hx⟩ := List.append_of_mem (h.mem_iff.mpr (show 6 ∈ [0, 1, 2, 3, 4, 5, 6] by decide))
  have rot : xs.IsRotated ((b ++ a) ++ [6]) := by
    rw [hx]
    rw [show a ++ 6 :: b = (a ++ [6]) ++ b by simp, List.append_assoc b a [6]]
    exact List.isRotated_append
  exact ⟨b ++ a, (List.perm_append_right_iff [6]).mp (rot.perm.symm.trans h), rot⟩

-- An explicit public history records only pairs already seen, as arrival times.
def observed (t : ℕ) : List ℕ → List (ℕ × ℕ)
  | a :: b :: l =>
    if max a b ≤ t then (max a b, min a b) :: observed t (b :: l)
    else observed t (b :: l)
  | _ => []

def bit (e : ℕ × ℕ) : ℕ := 2^(7*e.1+e.2)

theorem visible_sum (t : ℕ) (xs : List ℕ) :
    visible t xs = ((observed t xs).map bit).sum := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b l =>
      rw [visible, observed, ih]
      split <;> simp [bit]

-- The dealer cannot distinguish two identical histories, irrespective of the
-- order in which the edges are traversed, the seating or any later events.
theorem sameIndex (p q : List ℕ) (i j : V) (t : ℕ)
    (a : p.getD i.val 6 = t) (b : q.getD j.val 6 = t)
    (h : (observed t (tour p)).Perm (observed t (tour q))) :
    addr p i = addr q j := by
  simp only [addr, a, b, visible_sum, (h.map bit).sum_eq]

end Seven
