import Coverage

/-!
# Decoding the visible edges

The inverse enumerates the 21 possible pairs of arrival times. Checking the inverse
on all canonical orders excludes collisions at every reachable address.
-/

namespace Seven

open scoped List

-- All possible arrival-time edges. Higher coordinate first.
def possible : List (ℕ × ℕ) :=
  [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (4, 3),
   (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5)]

def unpack (n : ℕ) := possible.filter fun e => (n >>> (7*e.1+e.2)) % 2 == 1

def histCheck (p : List ℕ) : Bool :=
  (List.finRange 7).all fun t =>
    decide ((observed t.val (tour p)).Perm (unpack (visible t.val (tour p))))
-- Check 720 orders at seven times, once for all clients of the inverse.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 14000 in
theorem histAll :
    ([0, 1, 2, 3, 4, 5] : List ℕ).permutations'.all histCheck = true := by decide +kernel

theorem unpacks (p : List ℕ) (hp : valid p) (t : V) :
    (observed t.val (tour p)).Perm (unpack (visible t.val (tour p))) := by
  have h := List.all_eq_true.mp histAll p (List.mem_permutations'.mpr hp)
  unfold histCheck at h
  exact of_decide_eq_true (List.all_eq_true.mp h t (List.mem_finRange _))

-- Equality of the bit encodings also implies equality of public edge sets.
theorem noCollision (p q : List ℕ) (hp : valid p) (hq : valid q) (t : V)
    (h : visible t.val (tour p) = visible t.val (tour q)) :
    (observed t.val (tour p)).Perm (observed t.val (tour q)) := by
  calc
    _ ~ unpack (visible t.val (tour p)) := unpacks p hp t
    _ ~ unpack (visible t.val (tour q)) := by rw [h]
    _ ~ _ := (unpacks q hq t).symm

end Seven
