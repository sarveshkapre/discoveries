import Six

/-!
A kernel-checked finite prefix for the six-coefficient rule. After testing
all integers through m, the state records the chosen terms and completed
marks in two sets of bits and remembers the last five terms. The invariant
relates both sets *exactly* to a run of the original predicate.
-/

namespace SignedGreedy.Six
namespace Prefix

structure State where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  t : ℤ
  count : ℕ
  picked : ℕ
  marks : ℕ

def put (b : ℕ) (x : ℤ) : ℕ :=
  if 0 < x then b ||| (1 <<< x.toNat) else b

def has (b : ℕ) (x : ℤ) : Bool :=
  decide (0 < x) && b.testBit x.toNat

def newMark (u : State) (x : ℤ) : ℤ :=
  -15*u.p + 13*u.q + 2*u.r + 16*u.s - 12*u.t - 3*x

def bad (u : State) (x : ℤ) : Bool :=
  has u.marks x || decide (newMark u x = x) || has u.picked (newMark u x)

def accept (u : State) (x : ℤ) : State :=
  ⟨u.q, u.r, u.s, u.t, x, u.count+1, put u.picked x, put u.marks (newMark u x)⟩

def trial (u : State) (x : ℤ) : State :=
  if bad u x then u else accept u x

def scan : ℕ → State
  | 0 => ⟨1,2,3,4,5,5,put (put (put (put (put 0 1) 2) 3) 4) 5,0⟩
  | n+1 => trial (scan n) (n+6 : ℕ)

def verify (u : State) : Bool :=
  decide (u.count = 213) && decide (u.p = 446) && decide (u.q = 447) &&
  decide (u.r = 448) && decide (u.s = 450) && decide (u.t = 500) &&
  decide (u.marks >>> 501 = 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem checked : verify (scan 495) = true := by decide +kernel

theorem has_put (b : ℕ) (x y : ℤ) :
    has (put b x) y = true ↔ has b y = true ∨ (0 < y ∧ x = y) := by
  by_cases hx : 0 < x
  · simp only [put, if_pos hx, has, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hy,hb|eq⟩
      · exact .inl ⟨hy,hb⟩
      · exact .inr ⟨hy,by omega⟩
    · rintro (⟨hy,hb⟩|⟨hy,rfl⟩)
      · exact ⟨hy,.inl hb⟩
      · exact ⟨hy,.inr rfl⟩
  · rw [put, if_neg hx]
    exact ⟨fun h => .inl h, fun h => h.elim id (fun _ => by omega)⟩

structure Inv (a : ℕ → ℤ) (m : ℕ) (u : State) : Prop where
  size : 5 ≤ u.count
  p : a (u.count-5) = u.p
  q : a (u.count-4) = u.q
  r : a (u.count-3) = u.r
  s : a (u.count-2) = u.s
  t : a (u.count-1) = u.t
  last : a (u.count-1) ≤ (m : ℤ)
  next : (m : ℤ) < a u.count
  picked : ∀ y, has u.picked y = true ↔ ∃ i, i < u.count ∧ a i = y
  marks : ∀ y, 0 < y → (has u.marks y = true ↔ ∃ i, i+5 < u.count ∧ rule.old a i = y)

variable {a : ℕ → ℤ} {m : ℕ} {u : State}

theorem initial (g : Greedy rule a) : Inv a 5 (scan 0) := by
  have first (i : ℕ) (hi : i < 5) : a i = (i : ℤ) + 1 := by
    induction i with
    | zero => simpa using g.start
    | succ i ih =>
      have prev := ih (by omega)
      have ok : rule.Allowed a i (a i + 1) := by
        rw [Rule.Allowed, show rule.h = 5 from rfl]
        exact ⟨fun j hj => by omega, fun hj => by omega⟩
      have := g.least i _ (by omega) ok
      have := g.step i
      omega
  have h0 := first 0 (by decide)
  have h1 := first 1 (by decide)
  have h2 := first 2 (by decide)
  have h3 := first 3 (by decide)
  have h4 := first 4 (by decide)
  have h5 := g.lower 5
  refine ⟨by decide, h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · change a 4 ≤ (5 : ℤ)
    omega
  · change (5 : ℤ) < a 5
    omega
  · intro y
    simp only [scan, has_put, show has 0 y = false by simp [has], Bool.false_eq_true, false_or]
    constructor
    · rintro ((((_|_)|_)|_)|_)
      · exact ⟨0,by decide, by omega⟩
      · exact ⟨1,by decide, by omega⟩
      · exact ⟨2,by decide, by omega⟩
      · exact ⟨3,by decide, by omega⟩
      · exact ⟨4,by decide, by omega⟩
    · rintro ⟨i,hi,e⟩
      have := first i hi
      omega
  · intro y _
    simp only [scan, has, Nat.zero_testBit, Bool.and_false, Bool.false_eq_true, false_iff,
      not_exists]
    intro i hi
    omega

theorem mark (h : Inv a m u) (x : ℤ) :
    rule.mark a (u.count-5) x = newMark u x := by
  have := h.size
  rw [mark_eq, show u.count-5+1=u.count-4 by omega,
    show u.count-5+2=u.count-3 by omega, show u.count-5+3=u.count-2 by omega,
    show u.count-5+4=u.count-1 by omega, h.p, h.q, h.r, h.s, h.t]
  rfl

theorem allowed (h : Inv a m u) (x : ℤ) (hx : 0 < x) :
    rule.Allowed a (u.count-1) x ↔ bad u x ≠ true := by
  have := h.size
  rw [Rule.Allowed, show rule.h = 5 from rfl, Nat.sub_add_cancel (show 1 ≤ u.count by omega),
    mark h x]
  simp only [ne_eq, bad, Bool.or_eq_true, decide_eq_true_eq, h.marks x hx, h.picked]
  constructor
  · rintro ⟨old,ok⟩ ((⟨i,hi,e⟩|e)|⟨j,hj,e⟩)
    · exact old i (by omega) e
    · exact (ok h.size).1 e
    · exact (ok h.size).2 j (by omega) e.symm
  · intro no
    refine ⟨fun i hi e => no (.inl (.inl ⟨i,by omega,e⟩)), fun _ =>
      ⟨fun e => no (.inl (.inr e)), fun j hj e => no (.inr ⟨j,by omega,e.symm⟩)⟩⟩

theorem update (g : Greedy rule a) (h : Inv a m u) :
    Inv a (m+1) (trial u (m+1 : ℕ)) := by
  have hs := h.size
  have hlast := h.last
  have hnext := h.next
  rw [trial]
  split
  next badx =>
    refine { h with last := by omega, next := ?_ }
    have ne : a u.count ≠ ((m+1 : ℕ) : ℤ) := by
      intro e
      have ok := g.ok (u.count-1)
      rw [Nat.sub_add_cancel (show 1 ≤ u.count by omega), e] at ok
      exact (allowed h _ (by omega)).1 ok badx
    omega
  next good =>
    have ok := (allowed h _ (by omega)).2 good
    have small := g.least _ _ (by omega) ok
    rw [Nat.sub_add_cancel (show 1 ≤ u.count by omega)] at small
    have e : a u.count = ((m+1 : ℕ) : ℤ) := by omega
    constructor <;> simp only [accept]
    · omega
    · rw [show u.count+1-5=u.count-4 by omega, h.q]
    · rw [show u.count+1-4=u.count-3 by omega, h.r]
    · rw [show u.count+1-3=u.count-2 by omega, h.s]
    · rw [show u.count+1-2=u.count-1 by omega, h.t]
    · rw [Nat.add_sub_cancel, e]
    · rw [Nat.add_sub_cancel, e]
    · have := g.step u.count
      omega
    · intro y
      rw [has_put, h.picked]
      constructor
      · rintro (⟨i,hi,eq⟩|⟨_,eq⟩)
        · exact ⟨i,by omega,eq⟩
        · exact ⟨u.count,by omega,e.trans eq⟩
      · rintro ⟨i,hi,eq⟩
        rcases Nat.lt_or_ge i u.count with lt|ge
        · exact .inl ⟨i,lt,eq⟩
        · rw [show i=u.count by omega, e] at eq
          exact .inr ⟨by omega,eq⟩
    · intro y hy
      have completed : rule.old a (u.count-5) = newMark u (m+1 : ℕ) := by
        rw [Rule.old, show rule.h = 5 from rfl, Nat.sub_add_cancel hs, e, mark h]
      rw [has_put, h.marks _ hy]
      constructor
      · rintro (⟨i,hi,eq⟩|⟨_,eq⟩)
        · exact ⟨i,by omega,eq⟩
        · exact ⟨u.count-5,by omega,completed.trans eq⟩
      · rintro ⟨i,hi,eq⟩
        rcases Nat.lt_or_ge (i+5) u.count with lt|ge
        · exact .inl ⟨i,lt,eq⟩
        · rw [show i=u.count-5 by omega, completed] at eq
          exact .inr ⟨hy,eq⟩

theorem run (g : Greedy rule a) (n : ℕ) : Inv a (n+5) (scan n) := by
  induction n with
  | zero => exact initial g
  | succ n ih =>
    rw [scan]
    exact update g ih

theorem unpack (h : Inv a 500 u) (hc : verify u = true) :
    a 208 = 446 ∧ a 209 = 447 ∧ a 210 = 448 ∧ a 211 = 450 ∧ a 212 = 500 ∧
    ∀ i, i+5 ≤ 212 → rule.old a i ≤ 500 := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨count,p⟩,q⟩,r⟩,s⟩,t⟩,bound⟩ := hc
  have ha := h.p.trans p
  have hb := h.q.trans q
  have hc := h.r.trans r
  have hd := h.s.trans s
  have he := h.t.trans t
  rw [count] at ha hb hc hd he
  refine ⟨ha,hb,hc,hd,he,?_⟩
  intro i hi
  by_contra! large
  have hit := (h.marks (rule.old a i) (by omega)).2 ⟨i, by omega, rfl⟩
  have zero := congrArg (fun b : ℕ => b.testBit ((rule.old a i).toNat - 501)) bound
  simp only [Nat.testBit_shiftRight, Nat.zero_testBit,
    Nat.add_sub_of_le (show 501 ≤ (rule.old a i).toNat by omega)] at zero
  simp [has, zero] at hit

end Prefix

/-- The first 213 chosen terms end with the gaps 1, 1, 2, 50.
No earlier mark can obstruct the start of the next stage. -/
theorem seed {a : ℕ → ℤ} (g : Greedy rule a) :
    a 208 = 446 ∧ a 209 = 447 ∧ a 210 = 448 ∧ a 211 = 450 ∧ a 212 = 500 ∧
    ∀ i, i+5 ≤ 212 → rule.old a i ≤ 500 :=
  Prefix.unpack (Prefix.run g 495) Prefix.checked

end SignedGreedy.Six
