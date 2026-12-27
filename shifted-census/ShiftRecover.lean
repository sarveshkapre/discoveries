module

public import ShiftMoment

@[expose] public section

/-! Exact row multiplicities by integer interpolation. A test polynomial
depends on the two finite levels but it is the same for both. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

def isolate (a : ℕ) : List Word → Weight
  | [] => fun _ => 1
  | t::l => if t.length=a then isolate a l else
      fun j => ((j:ℤ) - t.length) * isolate a l j

def freq (a : ℕ) : List Word → ℕ
  | [] => 0
  | t::l => (if t.length=a then 1 else 0) + freq a l

theorem counts (a : ℕ) (l : List Word) :
    0 < freq a l ↔ ∃ w ∈ l, w.length=a := by
  induction l with
  | nil => simp [freq]
  | cons w l ih =>
    by_cases h : w.length=a
    · simp [freq,h]
    · simp [freq,h,ih]

theorem isolate_self (a : ℕ) (l : List Word) : isolate a l a ≠ 0 := by
  induction l with
  | nil => simp [isolate]
  | cons w l ih =>
    by_cases h : w.length=a
    · rwa [isolate,if_pos h]
    · rw [isolate, if_neg h]
      exact mul_ne_zero (sub_ne_zero.mpr (by omega)) ih

theorem isolate_other {l : List Word} (h : w ∈ l) (e : w.length ≠ a) :
    isolate a l w.length = 0 := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [isolate,e]
    · rw [isolate]
      split <;> simp [ih h]

theorem pick_freq (a : ℕ) (l l' : List Word) (h : l' ⊆ l) :
    total (isolate a l) l' = isolate a l a * (freq a l' : ℤ) := by
  induction l' with
  | nil => simp [freq]
  | cons w t ih =>
    rw [total_cons,ih (fun _ e => h (.tail _ e)),freq]
    by_cases b : w.length=a
    · rw [if_pos b,b]; push_cast; ring
    · rw [if_neg b,isolate_other (h (by simp)) b]; simp

theorem isolate_same (gu : Good u) (gv : Good v) (hc : ∀ n, census u n = census v n)
    (a : ℕ) (l : List Word) (d : ℕ) :
    Same u v (fun j => isolate a l j * pw d j) := by
  induction l generalizing d with
  | nil => simpa only [isolate,one_mul] using (moments gu gv hc d).1
  | cons w l ih =>
    by_cases b : w.length = a
    · simpa only [isolate, if_pos b] using ih d
    · simp only [isolate, if_neg b]
      refine ((ih (d+1)).sub ((ih d).scale w.length)).change ?_
      intro j
      simp only [pw, pow_succ]
      ring

theorem row_census (gu : Good u) (gv : Good v) (hc : ∀ n, census u n = census v n)
    (n a : ℕ) : freq a (layer n u) = freq a (layer n v) := by
  let l := layer n u ++ layer n v
  have h := isolate_same gu gv hc a l 0 n
  simp only [pw,pow_zero,mul_one] at h
  rw [pick_freq _ _ _ (fun _ e => List.mem_append.mpr (.inl e)),
      pick_freq _ _ _ (fun _ e => List.mem_append.mpr (.inr e))] at h
  exact Int.ofNat_inj.mp (mul_left_cancel₀ (isolate_self a l) h)

end Shift
