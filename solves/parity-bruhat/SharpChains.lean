import RankSchedule

/- Lower bounds for the alternating extremal words. The two-step
   transition forces the cost of two extra comparisons at every size. -/
namespace RankSlack

def U (m : Nat) : Word := fun i => if i = m then 1 else i+1
def V (m : Nat) : Word := fun i =>
  if i = 1 then 1 else if i ≤ m-2 then i+2 else if i = m-1 then 2 else 3
def Z (m : Nat) : Word := fun i =>
  if i = 1 then 1 else if i = m then 2 else i+1
def I : Word := fun i => i

theorem flat (w : Word) {a b q : Nat} (ab : a ≤ b)
    (large : ∀ i, a < i → i ≤ b → q < w i) : R w b q = R w a q := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ b ih =>
    by_cases same : a = b + 1
    · rw [same]
    have h := large (b+1) (by omega) (by omega)
    have recB := ih (by omega) (fun i x y => large i x (by omega))
    simp only [R, recB, ite_eq_right (Nat.not_le_of_lt h), Nat.add_zero]

variable {m k : Nat} {a b c : Tape}

theorem last_one (h : 3 ≤ m) : R (U m) (m-1) 1 = 0 := by
  refine flat (U m) (a:=0) (q:=1) (by omega) ?_
  intro i p hi
  simp only [U]
  split <;> omega

theorem two_small (h : 3 ≤ m) : R (U m) 2 3 = 2 := by
  simp [R,U, show 1 ≠ m by omega, show 2 ≠ m by omega]

theorem gapV (h : 3 ≤ m) : R (V m) (m-1-1) 3 = 1 := by
  have f : R (V m) (m-1-1) 3 = R (V m) 1 3 := by
    apply flat (V m) (by omega)
    intro i p hi
    simp only [V]
    split
    · omega
    split <;> omega
  rw [f]
  simp [R, V]

theorem gapZ (h : 3 ≤ m) : R (Z m) (m-1) 2 = 1 := by
  have f : R (Z m) (m-1) 2 = R (Z m) 1 2 := by
    apply flat (Z m) (by omega)
    intro i p hi
    simp only [Z]
    split
    · omega
    split <;> omega
  rw [f]
  simp [R, Z]

theorem outward (h : 3 ≤ m) {w : Word} (one : w 1 = 1)
    (A : Schedule m k a) (B : Serves m (U m) w a b) :
    m + a m ≤ 1 + b 1 := by
  refine force_time A B (a:=m) (b:=1) (q:=1) (by omega) (by omega)
    (by omega) (by omega) ?_
  rw [last_one h]
  simp [R, one]

theorem two_steps (h : 3 ≤ m) (A : Schedule m k a) (B : Schedule m k b)
    (C : Schedule m k c) (left : Serves m (U m) (V m) a b)
    (right : Serves m (V m) (U m) b c) :
    a m + 2*(m-2) ≤ c m := by
  have p := outward h (w:=V m) (by simp [V]) A left
  have r := force_time B right (a:=m-1) (b:=2) (q:=3)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [gapV h,two_small h]; decide)
  have := B.2 1 (m-1) (by omega) (by omega) (by omega)
  have := C.2 2 m (by omega) (by omega) (by omega)
  omega

theorem even_end (h : 3 ≤ m) (A : Schedule m k a) (B : Schedule m k b)
    (C : Schedule m k c) (left : Serves m (U m) (Z m) a b)
    (right : Serves m (Z m) I b c) :
    a m + 2*(m-2) + 1 ≤ k := by
  have p := outward h (w:=Z m) (by simp [Z]) A left
  have r := force_time B right (a:=m) (b:=2) (q:=2)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [gapZ h]; decide)
  have := B.2 1 m (by omega) (by omega) (by omega)
  have := C.1 2 (by omega) (by omega)
  omega

def Alternates (m k : Nat) (u v : Nat → Tape) (n : Nat) :=
  (∀ i, i ≤ n → Schedule m k (u i)) ∧
  ∀ i, i < n → Schedule m k (v i) ∧
    Serves m (U m) (V m) (u i) (v i) ∧ Serves m (V m) (U m) (v i) (u (i+1))

variable {u v : Nat → Tape} {n : Nat}

theorem pairs (h : 3 ≤ m) (chain : Alternates m k u v n) :
    (2*n)*(m-2) ≤ u n m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have shorter : Alternates m k u v n :=
      ⟨fun i b => chain.1 i (by omega), fun i b => chain.2 i (by omega)⟩
    have before := ih shorter
    obtain ⟨B,p,q⟩ := chain.2 n (by omega)
    have := two_steps h (chain.1 n (by omega)) B (chain.1 (n+1) (by omega)) p q
    rw [Nat.mul_succ,Nat.add_mul]
    omega

theorem odd_sharp (h : 3 ≤ m) (chain : Alternates m k u v n)
    (B : Schedule m k b) (last : Serves m (U m) (V m) (u n) b) :
    (2*n+1)*(m-2)+1 ≤ k := by
  have := pairs h chain
  have := outward h (w:=V m) (by simp [V]) (chain.1 n (by omega)) last
  have := B.1 1 (by omega) (by omega)
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem even_sharp (h : 3 ≤ m) (chain : Alternates m k u v n)
    (B : Schedule m k b) (C : Schedule m k c)
    (left : Serves m (U m) (Z m) (u n) b)
    (right : Serves m (Z m) I b c) :
    (2*n+2)*(m-2)+1 ≤ k := by
  have := pairs h chain
  have := even_end h (chain.1 n (by omega)) B C left right
  rw [Nat.add_mul]
  omega

#print axioms two_steps
#print axioms odd_sharp
#print axioms even_sharp
end RankSlack
