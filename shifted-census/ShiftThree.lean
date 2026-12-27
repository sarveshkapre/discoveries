module

public import ShiftLift

@[expose] public section

/-! The first row moment from three entries of a single rank census. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

def units : Weight := fun _ => 1
def rows : Weight := fun l => l

theorem single_count (m j : ℕ) : once m units j = oddI j + eps m := by
  unfold once units
  ring

theorem two_count (m j : ℕ) : twice m units j =
    5*(j:ℤ)+1+2*eps m * oddI j - 4*m := by
  unfold twice units
  linear_combination ep_sq m - ep_sq j

theorem count_mod (m : ℕ) (l : List Word) :
    total (twice m units) l - 2*eps m * total (once m units) l - total units l ≡
    5 * total rows l [ZMOD ((2*m+1:ℕ):ℤ)] := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [total_cons, two_count, single_count]
    have e : 5*(w.length:ℤ)+1+2*eps m*oddI w.length - 4*m + total (twice m units) l -
        2*eps m*(oddI w.length+eps m + total (once m units) l) -
        (units w.length + total units l) =
        5 * rows w.length - 2*((2*m+1:ℕ):ℤ) + (total (twice m units) l -
        2*eps m * total (once m units) l - total units l) := by
      rw [units,rows]
      push_cast
      linear_combination -2*ep_sq m
    rw [e,mul_add]
    apply Int.ModEq.add _ ih
    rw [Int.modEq_iff_dvd]
    exact ⟨2,by ring⟩

theorem three_counts (hp : (2*m+1).Prime) (g : Good w) (s : Small d w) (b : d+n ≤ m) :
    (census w (n+(2*m+1+(2*m+1))) : ℤ) - 2 * eps m * census w (n+(2*m+1)) -
      census w n ≡ 5 * total rows (layer n w) [ZMOD ((2*m+1:ℕ):ℤ)] := by
  have x := lift_level g s b (q:=units) (fun _ a e => projected_once hp units a e)
  have y := lift_level g s b (q:=units) (fun _ a e => projected_twice hp units a e)
  have rel := (y.sub (x.mul_left (2*eps m))).sub (Int.ModEq.refl (total units (layer n w)))
  have eq (l : List Word) : total units l = l.length := total_one l
  have h := rel.trans (count_mod m (layer n w))
  simp only [eq] at h
  exact h

end Shift
