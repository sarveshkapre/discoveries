import Column
namespace InitialPermutable.Swap

inductive Values : ℕ → Type
  | tip (x : ℕ) : Values 0
  | fork {h} (v w : Values h) : Values (h+1)

def val : {h : ℕ} → Values h → Vec h
  | _, .tip x => fun _ => x
  | _, .fork v w => fun p => if p.1 = 0 then val v p.2 else val w p.2

def plus : {h : ℕ} → Values h → Values h → Values h
  | _, .tip x, .tip y => .tip (x+y)
  | _, .fork a b, .fork c d => .fork (plus a c) (plus b d)

theorem addVal {h : ℕ} (v w : Values h) (p : State h) : val (plus v w) p = val v p + val w p := by
  induction v with
  | tip x => cases w; rfl
  | fork a b ia ib =>
    cases w
    simp only [plus,val]
    split <;> [apply ia; apply ib]

/-- The two transfer matrices acting on an integer column.
A split stores the two top-bit alternatives. -/
def act : {h : ℕ} → Bit → Values h → Values h
  | _, _, .tip x => .tip x
  | _, d, .fork v w =>
    let z := act d v
    let x := act 0 z
    let y := act 1 z
    if d = 0 then .fork x y else
      let u := act d w
      .fork (plus x (act 1 u)) (plus y (act 0 u))
termination_by h => h

theorem act_eq {h : ℕ} (v : Values h) (d : Bit) : val (act d v) = T h d (val v) := by
  induction h generalizing d with
  | zero => cases v; funext p; rw [Tzero,act]
  | succ h ih =>
    cases v with
    | fork x y =>
      funext s
      obtain ⟨b,p⟩ := s
      rw [act,Tstep,Fin.sum_univ_two]
      fin_cases b <;> fin_cases d <;>
        norm_num [val,addVal,ih]; rfl

def ones : (h : ℕ) → Values h
  | 0 => .tip 1
  | h+1 => .fork (ones h) (ones h)

def powerVec (h : ℕ) : ℕ → Values h
  | 0 => ones h
  | k+1 => act 1 (powerVec h k)

def lowerInt : ℕ := 16241^256 / 10000^256
def upperInt : ℕ := 16274^255 / 10000^255 + 1

def test : {h : ℕ} → Values h → Values h → Bool
  | _, .tip x, .tip y => decide (0 < x ∧ lowerInt * x ≤ y ∧ y ≤ upperInt * x)
  | _, .fork a b, .fork c d => test a c && test b d

theorem test_ok {h : ℕ} (v w : Values h) (ht : test v w = true) (p : State h) :
    0 < val v p ∧ lowerInt * val v p ≤ val w p ∧ val w p ≤ upperInt * val v p := by
  induction v with
  | tip x =>
    cases w
    simpa only [test,decide_eq_true_eq,val] using ht
  | fork a b ia ib =>
    cases w with
    | fork c d =>
      rw [test,Bool.and_eq_true] at ht
      simp only [val]
      split
      · exact ia c ht.1 _
      · exact ib d ht.2 _

def cert (h : ℕ) : Bool := let v := powerVec h 8; test v (act 1 v)
/-- Native evaluation is isolated to this finite integer check. -/
theorem certificate : cert 8 = true := by native_decide

theorem inequalities :
    ∃ v : Vec 8, ∀ p, 0 < v p ∧ lowerInt * v p ≤ T 8 1 v p ∧ T 8 1 v p ≤ upperInt * v p := by
  let x := powerVec 8 8
  refine ⟨val x,fun p => ?_⟩
  rw [← act_eq]
  exact test_ok x (act 1 x) certificate p
#print axioms inequalities
end InitialPermutable.Swap
