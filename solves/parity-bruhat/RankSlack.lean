import Std

/-!
A word is read at positions 1 through m. Its prefix count at cut q is
the number of entries at most q. The condition Full is the rank-table
characterization of a permutation of 1 through m.
-/
namespace RankSlack
abbrev Word := Nat → Nat

def R (w : Word) : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, q => R w i q + if w (i+1) ≤ q then 1 else 0

def Full (m : Nat) (w : Word) := ∀ q, q ≤ m → R w m q = q

theorem grow (w : Word) {i j : Nat} (lt : i ≤ j) (q : Nat) :
    R w i q ≤ R w j q ∧ R w j q + i ≤ R w i q + j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            simp [R]
  | succ j ih =>
    by_cases b : i = j + 1
    · subst i
      simp
    have := ih (by omega)
    simp only [R]
    split <;> omega

theorem cut (w : Word) (i : Nat) {q r : Nat} (le : q ≤ r) :
    R w i q ≤ R w i r := by
  induction i with
  | zero => simp [R]
  | succ i ih =>
    simp only [R]
    split <;> split <;> omega

theorem cutGrowth (w : Word) {q r : Nat} (le : q ≤ r)
    {i j : Nat} (ij : i ≤ j) :
    R w i r + R w j q ≤ R w i q + R w j r := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            simp [R]
  | succ j ih =>
    by_cases b : i = j + 1
    · subst i
      omega
    have := ih (by omega)
    simp only [R]
    split <;> split <;> omega

variable {m : Nat} {u v : Word}

theorem envelope (ok : Full m u) {i q : Nat} (hi : i ≤ m) (hq : q ≤ m) :
    R u i q ≤ i ∧ R u i q ≤ q ∧ i + q ≤ m + R u i q := by
  have bottom := grow u (Nat.zero_le i) q
  have top := grow u hi q
  have := ok q hq
  simp only [R] at bottom
  omega

def good (w : Word) : Nat :=
  if R w 1 1 = 1 ∨ R w 2 2 = 2 then 1 else 0

theorem bit (w : Word) : good w ≤ 1 := by
  unfold good
  split <;> omega

theorem corners (h : 3 ≤ m) (ok : Full m u) (hit : good u = 1) :
    1 ≤ R u 1 2 ∧ 1 ≤ R u 2 1 := by
  have a := grow u (show 1 ≤ 2 by decide) 1
  have b := grow u (show 1 ≤ 2 by decide) 2
  have c := cut u 1 (show 1 ≤ 2 by decide)
  have d := cutGrowth u (show 1 ≤ 2 by decide) (show 2 ≤ m by omega)
  have := ok 1 (by omega)
  have := ok 2 (by omega)
  unfold good at hit
  split at hit <;> omega

theorem early (h : 3 ≤ m) (U : Full m u) (V : Full m v)
    {i j q : Nat} (hi : i ≤ m) (hj : j ≤ m) (hq : q ≤ m)
    (shift : i = m ∨ j + (m - 2) + good v ≤ i + good u) :
    R v j q ≤ R u i q := by
  have l := envelope U hi hq
  have r := envelope V hj hq
  have bu := bit u
  have bv := bit v
  by_cases b : i = m
  · subst i
    rw [U q hq]
    omega
  by_cases c : j = 0
  · subst j
    simp [R]
  by_cases z : q = 0
  · omega
  by_cases g : good u = 1
  · have cornersU := corners h U g
    have im : 1 ≤ i := by omega
    have enough : 2 ≤ q → 1 ≤ R u i q := by
      intro qq
      have := grow u im 2
      have := cut u i qq
      omega
    have enough' : 2 ≤ i → 1 ≤ R u i q := by
      intro ii
      have := grow u ii 1
      have := cut u i (show 1 ≤ q by omega)
      omega
    by_cases e : j = 1
    · by_cases f : q = 1
      · subst j
        subst q
        have defv : R v 1 1 = 1 → good v = 1 := by
          intro hv
          simp [good, hv]
        omega
      have := enough (by omega)
      omega
    have ej : j = 2 := by omega
    subst j
    have := enough' (by omega)
    by_cases f : q = 2
    · subst q
      have defv : R v 2 2 = 2 → good v = 1 := by
        intro hv
        simp [good, hv]
      omega
    omega
  have ej : j = 1 := by omega
  subst j
  by_cases f : q = 1
  · subst q
    have defv : R v 1 1 = 1 → good v = 1 := by
      intro hv
      simp [good, hv]
    omega
  omega

/- Insert k new greatest letters in increasing order. Place shift of
them first, then the entire old word, followed by the rest. -/
def lifted (m : Nat) (w : Word) (shift t q : Nat) : Nat :=
  let i := min m (t - shift)
  if q ≤ m then R w i q else i + min (t-i) (q-m)

theorem blocks (h : 3 ≤ m) (U : Full m u) (V : Full m v) {a b : Nat}
    (sep : a + (m - 2) + good v ≤ b + good u) (t q : Nat) :
    lifted m v b t q ≤ lifted m u a t q := by
  have bu := bit u
  have bv := bit v
  unfold lifted
  dsimp only
  by_cases cmp : q ≤ m
  · rw [ite_eq_left cmp,ite_eq_left cmp]
    by_cases empty : t ≤ b
    · have : min m (t - b) = 0 := by omega
      simp [this, R]
    exact early h U V (Nat.min_le_left _ _) (Nat.min_le_left _ _) cmp (by omega)
  rw [ite_eq_right cmp,ite_eq_right cmp]
  omega

theorem poset_bound {I : Type} (w : I → Word) (edge : I → I → Prop)
    (level : I → Nat) (L : Nat) (h : 3 ≤ m)
    (ranked : ∀ a b, edge a b → level a < level b)
    (height : ∀ a, level a ≤ L) (perm : ∀ a, Full m (w a)) :
    ∃ shift : I → Nat, (∀ a, shift a ≤ L * (m - 2) + 1) ∧
       ∀ a b, edge a b → ∀ t q,
        lifted m (w b) (shift b) t q ≤ lifted m (w a) (shift a) t q := by
  refine ⟨fun a => level a * (m-2) + good (w a), ?_, ?_⟩
  · intro a
    dsimp only
    have := Nat.mul_le_mul_right (m-2) (height a)
    have := bit (w a)
    omega
  intro a b e t q
  dsimp only
  have lg := Nat.mul_le_mul_right (m-2) (ranked a b e)
  rw [Nat.succ_mul] at lg
  exact blocks h (perm a) (perm b) (by omega) t q

#print axioms early
#print axioms blocks
#print axioms poset_bound
end RankSlack
