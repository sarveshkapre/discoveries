module

public import ShiftLift
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Two triangular operations recover all powers of the number of rows.
An auxiliary copy of every moment keeps track of odd row counts. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

def pw (d : ℕ) : Weight := fun j => (j:ℤ)^d
def opw (d : ℕ) : Weight := fun j => oddI j * pw d j
def rest (d b : ℕ) : Weight := fun j =>
  ∑ t ∈ range d, (b:ℤ)^(d-t) * d.choose t * pw t j

theorem translate (d b j : ℕ) : pw d (j+b) = pw d j + rest d b j := by
  unfold rest pw
  rw [Nat.cast_add,add_pow, sum_range_succ, Nat.sub_self, pow_zero,Nat.choose_self,
    Nat.cast_one,mul_one,mul_one,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem same_rest (d b : ℕ) (z : Weight)
    (h : ∀ t < d, Same u v (fun j => z j * pw t j)) :
    Same u v (fun j => z j * rest d b j) := by
  refine (same_sum (k:=d) (F:=fun t j => ((b:ℤ)^(d-t) * d.choose t) *
    (z j * pw t j)) (fun t ht => (h t ht).scale _)).change ?_
  intro j
  rw [rest,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem same_translate (d b : ℕ) (z : Weight)
    (h : ∀ t ≤ d, Same u v (fun j => z j * pw t j)) :
    Same u v (fun j => z j * pw d (j+b)) := by
  refine ((h d le_rfl).add (same_rest d b z (fun t ht => h t ht.le))).change ?_
  intro j
  rw [translate, mul_add]

theorem same_eps (h : Same u v q) (e : Same u v (fun j => oddI j * q j)) :
    Same u v (fun j => eps j * q j) := by
  refine (h.sub (e.scale 2)).change ?_
  intro j
  rw [ep_odd]
  ring

theorem same_parity (gu : Good u) (gv : Good v)
    (h : Same u v (pw d)) (low : ∀ t < d, Same u v (pw t) ∧ Same u v (opw t)) :
    Same u v (opw d) := by
  apply h.jump gu gv once (fun m => 2*m+1)
    (fun _ hp t gt st => projected_once hp _ gt st) (c:=1) (by decide)
  intro m
  have hp (b : ℕ) : Same u v (rest d b) := by
    simpa only [one_mul] using same_rest (u:=u) (v:=v) d b (fun _ => 1)
      (fun t ht => by simpa only [one_mul] using (low t ht).1)
  have he (b : ℕ) := same_eps (hp b)
    (same_rest d b oddI (fun t ht => (low t ht).2))
  refine ((((h.scale (eps m)).add (he 1)).add ((hp 2).scale (eps m))).sub
    (he 2)).change ?_
  intro j
  rw [once,opw,translate,translate]
  ring

theorem same_successor (gu : Good u) (gv : Good v)
    (h : ∀ t ≤ d, Same u v (pw t) ∧ Same u v (opw t)) :
    Same u v (pw (d+1)) := by
  apply (h d le_rfl).1.jump gu gv twice (fun m => 2*m+1+(2*m+1))
    (fun _ hp t gt st => projected_twice hp _ gt st) (c:=5) (by decide)
  intro m
  have hp (b : ℕ) : Same u v (fun j => pw d (j+b)) := by
    simpa only [one_mul] using same_translate (u:=u) (v:=v) d b (fun _ => 1)
      (fun t ht => by simpa only [one_mul] using (h t ht).1)
  have ho (b : ℕ) := same_translate (u:=u) (v:=v) d b oddI
    (fun t ht => (h t ht).2)
  have he (b : ℕ) := same_eps (hp b) (ho b)
  have hr : Same u v (fun j => (j:ℤ)*rest d 4 j) := by
    apply same_rest
    intro t ht
    refine (h (t+1) ht).1.change ?_
    intro j
    unfold pw
    rw [pow_succ,mul_comm]
  have a := (hp 1).add ((ho 2).scale (2*eps m))
  have b := ((he 3).scale (2*eps m)).sub ((hp 3).scale 2)
  have e := ((hp 4).scale (2-4*(m:ℤ))).sub ((he 4).scale (2*eps m))
  refine (((a.add b).add e).add (hr.scale 4)).change ?_
  intro j
  have tr := translate d 4 j
  have top : pw (d+1) j = pw d j * (j:ℤ) := pow_succ _ _
  rw [twice,top]
  linear_combination
    -(pw d (j+4)) * ep_sq m +
    (2 * pw d (j+3) - pw d (j+4)) * ep_sq j -
    4 * (j:ℤ) * tr

theorem moments (gu : Good u) (gv : Good v) (hc : ∀ n, census u n = census v n)
    (d : ℕ) : Same u v (pw d) ∧ Same u v (opw d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have h : Same u v (pw d) := by
      cases d with
      | zero =>
        intro n
        have eq : pw 0 = fun _ => 1 := by funext j; simp [pw]
        rw [eq,total_one,total_one]
        exact congrArg Nat.cast (hc n)
      | succ d => exact same_successor gu gv (fun t ht => ih t (by omega))
    exact ⟨h,same_parity gu gv h ih⟩

end Shift
