module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push

@[expose] public section

/-! Strict partitions in increasing order, with one subtracted from each part.
The operators here are the transposes of the growth and exterior operators.
They act on integer-valued functions of arbitrary words. -/
namespace Shift
open Finset

abbrev Word := List ℕ
abbrev Obs := Word → ℤ

def headAt (i : ℕ) (f : Obs) : Obs := fun w => f (i :: w)
def endAt (i : ℕ) (f : Obs) : Obs := fun w => f (w ++ [i])
def Alt (f : Obs) : Prop := ∀ (w : Word) (a b : ℕ) (u : Word),
    f (w ++ a :: b :: u) = -f (w ++ b :: a :: u)

def adv (d : ℕ) (f : Obs) : Obs
  | [] => 0
  | a :: w => f ((a+d)::w) + adv d (headAt a f) w

def up (f : Obs) : Obs := fun w => f (0::w) + adv 1 f w

def walk : ℕ → Obs → Obs
  | 0, f => f
  | n+1, f => up (walk n f)

def Small (m : ℕ) (w : Word) : Prop := ∀ x ∈ w, x < m
def Above (a : ℕ) (w : Word) : Prop := ∀ x ∈ w, a < x
def Good (w : Word) : Prop := w.Pairwise (· < ·)

variable {a b d k m n : ℕ} {f g : Obs} {w : Word}

@[simp] theorem head_apply (a : ℕ) (f : Obs) (w : Word) : headAt a f w = f (a::w) := rfl
@[simp] theorem end_apply (a : ℕ) (f : Obs) (w : Word) : endAt a f w = f (w++[a]) := rfl
@[simp] theorem small_nil : Small m [] := by simp [Small]
@[simp] theorem small_cons : Small m (a::w) ↔ a < m ∧ Small m w := by simp [Small]
@[simp] theorem above_cons : Above b (a::w) ↔ b < a ∧ Above b w := by simp [Above]
@[simp] theorem good_nil : Good [] := by simp [Good]
@[simp] theorem good_cons : Good (a::w) ↔ Above a w ∧ Good w :=
  List.pairwise_cons
theorem Small.weaken (h : Small m w) (e : m ≤ n) : Small n w :=
  fun _ h' => Nat.lt_of_lt_of_le (h _ h') e

theorem Alt.pre (h : Alt f) (a : ℕ) : Alt (headAt a f) :=
  fun t x y u => h (a::t) x y u

theorem Alt.post (h : Alt f) (a : ℕ) : Alt (endAt a f) := by
  intro t x y u
  simpa using h t x y (u++[a])

theorem Alt.swap (h : Alt f) (a b : ℕ) (v : Word) :
    f (a::b::v) = -f (b::a::v) := h [] a b v

theorem Alt.kill (h : Alt f) (a : ℕ) (v : Word) : f (a::a::v) = 0 := by
  have := h.swap a a v
  omega

theorem Alt.minus (h : Alt f) (j : Alt g) : Alt (f-g) := by
  intro t x y u
  rw [Pi.sub_apply, Pi.sub_apply, h t x y, j t x y]
  ring

theorem adv_add (d : ℕ) (f g : Obs) : adv d (f+g) = adv d f + adv d g := by
  funext w
  induction w generalizing f g with
  | nil => simp [adv]
  | cons a w ih =>
    change (f+g) _ + adv d (headAt a f + headAt a g) w = _
    rw [ih]
    simp only [Pi.add_apply, adv]
    ring

theorem adv_scale (d : ℕ) (c : ℤ) (f : Obs) :
    adv d (fun w => c * f w) = fun w => c * adv d f w := by
  funext w
  induction w generalizing f with
  | nil => simp [adv]
  | cons a w ih =>
    simp only [adv]
    change c * f ((a+d)::w) + adv d (fun t => c * headAt a f t) w = _
    rw [ih]
    ring

theorem adv_sub (d : ℕ) (f g : Obs) : adv d (f-g) = adv d f - adv d g := by
  rw [show f-g = f + (fun t => (-1:ℤ)*g t) by funext t; simp [sub_eq_add_neg],
    adv_add, adv_scale]
  funext t
  simp [sub_eq_add_neg]

theorem up_sub (f g : Obs) : up (f-g) = up f - up g := by
  funext w
  simp only [up,adv_sub,Pi.sub_apply]
  ring

theorem up_add (f g : Obs) : up (f+g) = up f + up g := by
  funext w
  simp only [up,adv_add,Pi.add_apply]
  ring

theorem up_scale (c : ℤ) (f : Obs) :
    up (fun w => c * f w) = fun w => c * up f w := by
  funext w
  simp only [up,adv_scale]
  ring

theorem walk_sub (k : ℕ) (f g : Obs) : walk k (f-g) = walk k f - walk k g := by
  induction k with
  | zero => rfl
  | succ n ih => rw [walk,ih,up_sub]; rfl

theorem walk_up (n : ℕ) (f : Obs) : walk n (up f) = up (walk n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih]; rfl

theorem walk_add (n k : ℕ) (f : Obs) : walk (n+k) f = walk n (walk k f) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,walk,ih]; rfl

theorem Alt.advancing (h : Alt f) (d : ℕ) : Alt (adv d f) := by
  intro w a b u
  induction w generalizing f with
  | nil =>
    have hh : headAt b (headAt a f) = fun t => (-1:ℤ) * headAt a (headAt b f) t := by
      funext t
      simpa using h.swap a b t
    simp only [List.nil_append, adv, head_apply]
    rw [hh, adv_scale, h.swap (a+d) b u, h.swap a (b+d) u]
    ring
  | cons i w ih =>
    simp only [List.cons_append,adv]
    have he := h ((i+d)::w) a b u
    simp only [List.cons_append] at he
    rw [he, ih (h.pre i)]
    ring

theorem Alt.step (h : Alt f) : Alt (up f) := by
  intro w a b u
  unfold up
  have he := h (0::w) a b u
  simp only [List.cons_append] at he
  rw [he, h.advancing 1 w a b u]
  ring

theorem Alt.walk (h : Alt f) (k : ℕ) : Alt (Shift.walk k f) := by
  induction k with
  | zero => exact h
  | succ n ih => exact ih.step

theorem adv_end (a d : ℕ) (f : Obs) :
    endAt a (adv d f) = adv d (endAt a f) + endAt (a+d) f := by
  funext w
  induction w generalizing f with
  | nil => simp [adv]
  | cons b w ih =>
    have eq := ih (headAt b f)
    change adv d f (b::(w++[a])) = _
    simp only [Pi.add_apply, end_apply, adv] at *
    rw [eq]
    simp only [head_apply, List.cons_append]
    change _ + (adv d (headAt b (endAt a f)) w + _) = _
    ring

theorem up_end (a : ℕ) (f : Obs) :
    endAt a (up f) = up (endAt a f) + endAt (a+1) f := by
  funext w
  have e := congrFun (adv_end a 1 f) w
  simp only [Pi.add_apply, end_apply] at e
  simp only [Pi.add_apply,end_apply,up, List.cons_append]
  rw [e]
  ring

end Shift
