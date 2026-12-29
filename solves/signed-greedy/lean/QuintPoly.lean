import QuintTally

/-! Arithmetic for a uniform certificate. A polynomial comparison is accepted
only when its constant term and both higher coefficients suffice. -/
namespace SignedGreedy.Quint
structure Q where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace Q
def val (p : Q) (n : ℕ) : ℤ := p.a + p.b*n + p.c*n*n
def const (z : ℤ) : Q := ⟨z,0,0⟩
def plus (p t : Q) : Q := ⟨p.a+t.a,p.b+t.b,p.c+t.c⟩
def sub (p t : Q) : Q := ⟨p.a-t.a,p.b-t.b,p.c-t.c⟩
def scale (p : Q) (z : ℤ) : Q := ⟨p.a*z,p.b*z,p.c*z⟩
def half (p : Q) : Q := ⟨p.a/2,p.b/2,p.c/2⟩
def le (p t : Q) := decide (p.a ≤ t.a ∧ p.b ≤ t.b ∧ p.c ≤ t.c)
def lt (p t : Q) := decide (p.a < t.a ∧ p.b ≤ t.b ∧ p.c ≤ t.c)
def lane (p : Q) := decide (p.b%12=0 ∧ p.c%12=0)
def same (p t : Q) := decide (p.a%12=t.a%12) && p.lane && t.lane
def other (p t : Q) := decide (p.a%12≠t.a%12) && p.lane && t.lane

variable {p t : Q} {n : ℕ}

@[simp] theorem fixed (x : ℤ) (u : ℕ) : (const x).val u=x := by simp [const,val]
@[simp] theorem add_val (s r : Q) (u : ℕ) : (s.plus r).val u=s.val u+r.val u := by
  unfold plus val;dsimp;ring
@[simp] theorem sub_val (s r : Q) (u : ℕ) : (s.sub r).val u=s.val u-r.val u := by
  unfold sub val;dsimp;ring
@[simp] theorem scale_val (s : Q) (z : ℤ) (u : ℕ) : (s.scale z).val u=s.val u*z := by
  unfold scale val;dsimp;ring

theorem half_val (h : p.b%2=0 ∧ p.c%2=0) : p.half.val n=p.val n/2 := by
  have e : p.val n=2*p.half.val n+p.a%2 := by
    simp only [val,half]
    have eb : p.b=2*(p.b/2) := by omega
    have ec : p.c=2*(p.c/2) := by omega
    have ea : p.a=2*(p.a/2)+p.a%2 := by omega
    calc
      _ = 2*(p.a/2)+p.a%2 + 2*(p.b/2)*n + 2*(p.c/2)*n*n := by
        conv => lhs;rw [ea,eb,ec]
      _ = _ := by ring
  omega

theorem le_val (h : p.le t) : p.val n ≤ t.val n := by
  simp only [le,decide_eq_true_eq] at h
  have hn : (0:ℤ) ≤ n := by omega
  exact add_le_add (add_le_add h.1 (mul_le_mul_of_nonneg_right h.2.1 hn))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.2.2 hn) hn)

theorem lt_val (h : p.lt t) : p.val n < t.val n := by
  simp only [lt,decide_eq_true_eq] at h
  have hn : (0:ℤ) ≤ n := by omega
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le h.1 (mul_le_mul_of_nonneg_right h.2.1 hn))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.2.2 hn) hn)

theorem lane_val (h : p.lane) : p.val n%12=p.a%12 := by
  simp only [lane,decide_eq_true_eq] at h
  have e : p.b*n%12=0 := by rw [Int.mul_emod,h.1];simp
  have f : p.c*n%12=0 := by rw [Int.mul_emod,h.2];simp
  have g : p.c*n*n%12=0 := by rw [Int.mul_emod,f];simp
  unfold val;omega

theorem same_val (h : p.same t) : p.val n%12=t.val n%12 := by
  simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [lane_val h.1.2,lane_val h.2];exact h.1.1

theorem other_val (h : p.other t) : p.val n%12≠t.val n%12 := by
  simp only [other,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [lane_val h.1.2,lane_val h.2];exact h.1.1
end Q

structure Lane where
  lo : Q
  hi : Q

namespace Lane
def val (s : Lane) (n : ℕ) : Span := ⟨s.lo.val n,s.hi.val n⟩
def point (x : Q) : Lane := ⟨x,x⟩
def move (s : Lane) (x : Q) : Lane := ⟨s.lo.plus x,s.hi.plus x⟩
def separate (s t : Lane) := s.hi.lt t.lo || t.hi.lt s.lo || s.lo.other t.lo
def step (s : Lane) (x : Q) :=
  if s.lo.le x && x.le s.hi && s.lo.same x && x.same s.hi
  then s.hi.plus (Q.const 12) else x
def covers (s : Lane) (ts : List Lane) : Bool :=
  s.hi.lt (ts.foldl (fun x t => t.step x) s.lo)

variable {s t : Lane} {n : ℕ}

@[simp] theorem point_val (x : Q) (k : ℕ) : (point x).val k=Span.point (x.val k) := rfl

@[simp] theorem move_val (u : Lane) (x : Q) (k : ℕ) :
    (u.move x).val k=(u.val k).move (x.val k) := by
  simp [val,move,Span.move]

theorem sep (h : s.separate t) : (s.val n).misses (t.val n) := by
  simp only [separate,Bool.or_eq_true] at h
  unfold Span.misses
  apply decide_eq_true
  simp only [val]
  exact h.elim (fun h' => h'.elim (fun e => .inl (Q.lt_val e))
    (fun e => .inr (.inl (Q.lt_val e)))) (fun e => .inr (.inr (Q.other_val e)))

theorem forward {x : Q} {y : ℤ} (s : Lane) (l : x.val n≤y) (c : x.val n%12=y%12) :
    (s.step x).val n ≤ (s.val n).advance y ∧
    (s.step x).val n%12=((s.val n).advance y)%12 := by
  have h := (s.val n).advance_ge y
  unfold step
  split
  · rename_i b
    simp only [Bool.and_eq_true] at b
    obtain ⟨⟨⟨a,b⟩,d⟩,e⟩ := b
    have := Q.le_val (n:=n) a
    have := Q.le_val (n:=n) b
    have := Q.same_val (n:=n) d
    have := Q.same_val (n:=n) e
    simp only [Q.add_val,Q.fixed,Span.advance,val]
    constructor <;> split_ifs <;> omega
  · omega

end Lane
end SignedGreedy.Quint
