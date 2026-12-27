module

public import ShiftPrime

@[expose] public section

/-! Signed row observables and the alternating signs of all missing letters. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}

abbrev Weight := ℕ → ℤ

def oddI (r : ℕ) : ℤ := if r%2=1 then 1 else 0

@[simp] theorem odd_zero : oddI 0 = 0 := rfl
theorem odd_next (r : ℕ) : oddI (r+1) = 1-oddI r := by
  unfold oddI
  split_ifs <;> omega
@[simp] theorem odd_two (r : ℕ) : oddI (r+2) = oddI r := by
  rw [odd_next,odd_next]
  ring
theorem ep_odd (r : ℕ) : eps r = 1 - 2 * oddI r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [ep1,odd_next,ih]; ring
theorem odd_sq (r : ℕ) : oddI r * oddI r = oddI r := by
  unfold oddI
  split <;> rfl
theorem odd_ep (r : ℕ) : oddI r * eps r = -oddI r := by
  rw [ep_odd]
  linear_combination -2 * odd_sq r

def sgn (i j : ℕ) : ℤ := if i<j then 1 else if i=j then 0 else -1
def cross (i : ℕ) : Word → ℤ
  | [] => 1
  | j :: t => sgn i j * cross i t
def signW : Word → ℤ
  | [] => 1
  | i::t => cross i t * signW t

def obs (q : Weight) : Obs := fun t => signW t * q t.length

theorem sgn_smaller (h : a<b) : sgn a b = 1 := if_pos h
theorem sgn_larger (h : b<a) : sgn a b = -1 := by simp [sgn, Nat.not_lt.mpr h.le, h.ne']
@[simp] theorem sgn_same : sgn a a = 0 := by simp [sgn]
theorem sgn_swap (i j : ℕ) : sgn i j = -sgn j i := by
  rcases lt_trichotomy i j with l|e|g
  · rw [sgn_smaller l, sgn_larger l]; rfl
  · subst i; simp
  · rw [sgn_smaller g,sgn_larger g]

theorem cross_above (h : Above a w) : cross a w = 1 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨l, h⟩ := above_cons.mp h
    rw [cross, sgn_smaller l, ih h,one_mul]

theorem cross_below (h : Small a w) : cross a w = eps w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨l,h⟩ := small_cons.mp h
    rw [cross, sgn_larger l, ih h,List.length_cons,ep1,neg_one_mul]

theorem sign_inc (h : Good w) : signW w = 1 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨l,h⟩ := good_cons.mp h
    rw [signW,cross_above l,ih h,one_mul]

theorem obs_inc (q : Weight) (h : Good w) : obs q w = q w.length := by
  simp [obs,sign_inc h]

theorem obs_alt (q : Weight) : Alt (obs q) := by
  have cs (t : Word) (x y : ℕ) (u : Word) (i : ℕ) :
      cross i (t++x::y::u) = cross i (t++y::x::u) := by
    induction t with
    | nil => simp only [List.nil_append,cross]; ring
    | cons t v ih => simp only [List.cons_append,cross,ih]
  have sw (t : Word) (x y : ℕ) (u : Word) :
      signW (t++x::y::u) = - signW (t++y::x::u) := by
    induction t with
    | nil =>
      simp only [List.nil_append,signW,cross]
      rw [sgn_swap x y]
      ring
    | cons t v ih =>
      simp only [List.cons_append,signW]
      rw [cs v x y u t,ih,mul_neg]
  intro t x y u
  unfold obs
  rw [sw]
  simp

def before (i : ℕ) : Word → ℤ
  | [] => 1
  | j::w => (if j < i then -1 else 1) * before i w

theorem before_top (h : Small m w) : before m w = eps w.length := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨l,h⟩ := small_cons.mp h
    rw [before, if_pos l, ih h,List.length_cons,ep1,neg_one_mul]

theorem before_bot (w : Word) : before 0 w = 1 := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [before,ih]

theorem before_skip {i : ℕ} (hi : i ∉ w) : before (i+1) w = before i w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [before,before,ih hi.2]
    split_ifs <;> omega

theorem before_pair (h : Good w) (i : ℕ) :
    before (i+1) w + before i w = 2 * cross i w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨l,h⟩ := good_cons.mp h
    rw [before,before,cross]
    rcases lt_trichotomy i j with a|a|a
    · rw [if_neg (by omega), if_neg (by omega),sgn_smaller a,one_mul,one_mul,one_mul,ih h]
    · subst j
      have ht : i ∉ w := fun h' => (Nat.lt_irrefl i) (l _ h')
      rw [before_skip ht]
      simp
    · rw [if_pos (by omega), if_pos a,sgn_larger a]
      linear_combination -ih h

theorem sign_sum (h : Good w) (s : Small m w) :
    (∑ i ∈ range m, (-2 * eps i) * cross i w) = eps m * eps w.length - 1 := by
  let X (i : ℕ) := eps i * before i w
  have : (∑ i ∈ range m, (-2 * eps i) * cross i w) =
      ∑ i ∈ range m, (X (i+1)-X i) := by
    apply sum_congr rfl
    intro i _
    simp only [X,ep1]
    linear_combination eps i * (before_pair h i)
  rw [this,sum_range_sub]
  simp [X,before_bot,before_top s]

theorem cross_sq (i : ℕ) (w : Word) :
    cross i w * cross i w = if i ∈ w then 0 else 1 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [cross,mul_mul_mul_comm,ih]
    rcases lt_trichotomy i j with a|a|a
    · simp [sgn_smaller a, a.ne]
    · subst i; simp
    · simp [sgn_larger a,a.ne']

theorem cross_diag (h : Good w) (s : Small m w) :
    (∑ i ∈ range m, cross i w * cross i w) = (m:ℤ)-w.length := by
  induction w with
  | nil => simp [cross]
  | cons j w ih =>
    obtain ⟨l,h⟩ := good_cons.mp h
    obtain ⟨a,s⟩ := small_cons.mp s
    have out : j ∉ w := fun h' => (Nat.lt_irrefl j) (l _ h')
    have eq (i : ℕ) : cross i (j::w) * cross i (j::w) =
        cross i w * cross i w - (if i=j then 1 else 0) := by
      rw [cross_sq,cross_sq]
      by_cases e : i=j
      · simp [e,out]
      · simp [e]
    simp only [eq,sum_sub_distrib,ih h s,
      sum_ite_eq',mem_range,if_pos a,List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

end Shift
