import RankSchedule

/- Cut ranks of the ordinary maximum insertion and of maximum insertion
   followed by a matching of adjacent pairs in the remaining suffix.
   Only old value cuts 0 through m and proper prefixes are required. -/
namespace RankSlack

def plain (u : Word) (p t q : Nat) : Nat :=
  if t < p then R u t q else R u (t-1) q

def swapped (v : Word) (s t q : Nat) : Nat :=
  if t < s then R v t q else
  if (t-s)%2 = 0 then R v (t-1) q else
  R v (t-2) q + if v t ≤ q then 1 else 0

theorem remove_last (v : Word) {t : Nat} (ht : 1 ≤ t) (q : Nat) :
    R v t q = R v (t-1) q + if v t ≤ q then 1 else 0 := by
  cases t with
  | zero => omega
  | succ t => simp [R]

theorem partial_pair (v : Word) {s t : Nat} (hs : 1 ≤ s) (q : Nat) :
    swapped v s t q ≤ R v t q := by
  unfold swapped
  split
  · omega
  have g := (grow v (show t-1 ≤ t by omega) q).1
  split
  · exact g
  have := (grow v (show t-2 ≤ t-1 by omega) q).1
  have := remove_last v (t:=t) (by omega) q
  omega

theorem tight (v : Word) {s t q r : Nat} (hs : 1 ≤ s)
    (st : s ≤ t) (odd : (t-s)%2 = 1) (cmp : R v (t-1) q ≤ r) :
    (swapped v s t q ≤ r ↔ (v t ≤ q → q < v (t-1) → R v (t-1) q < r)) := by
  have h := remove_last v (t:=t-1) (by omega) q
  rw [show t-1-1 = t-2 by omega] at h
  unfold swapped
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  split <;> split at h <;> omega

theorem suffix_test {u v : Word} {m p s : Nat}
    (U : Full m u) (V : Full m v) (hp : 1 ≤ p) (hs : 1 ≤ s)
    (legal : s ≤ m+1) (even : (m+1-s)%2 = 0)
    (old : ∀ i q, i ≤ m → q ≤ m → R v i q ≤ R u i q) :
    (∀ t q, t ≤ m → q ≤ m → swapped v s t q ≤ plain u p t q) ↔
    (s ≤ p ∧ ∀ t q, p ≤ t → t ≤ m → t%2 = m%2 → q ≤ m →
      v t ≤ q → q < v (t-1) → R v (t-1) q < R u (t-1) q) := by
  constructor
  · intro H
    have sp : s ≤ p := by
      by_cases c : p < s
      · have z := H p m (by omega) (by omega)
        unfold swapped plain at z
        rw [ite_eq_left c,ite_eq_right (Nat.lt_irrefl p),
            before_old V (by omega),before_old U (by omega)] at z
        omega
      omega
    refine ⟨sp,?_⟩
    intro t q pt tm mod qm
    have z := H t q tm qm
    unfold plain at z
    rw [ite_eq_right (by omega)] at z
    exact (tight v hs (by omega) (by omega) (old (t-1) q (by omega) qm)).mp z
  rintro ⟨sp,criterion⟩ t q tm qm
  unfold plain
  split
  · exact Nat.le_trans (partial_pair v hs q) (old t q tm qm)
  have st : s ≤ t := by omega
  have pre := old (t-1) q (by omega) qm
  by_cases off : (t-s)%2 = 0
  · unfold swapped
    rw [ite_eq_right (by omega),ite_eq_left off]
    exact pre
  exact (tight v hs st (by omega) pre).mpr (criterion t q (by omega) tm (by omega) qm)

#print axioms partial_pair
#print axioms tight
#print axioms suffix_test
end RankSlack
