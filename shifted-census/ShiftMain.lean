module

public import ShiftRecover
public import ShiftDistance

@[expose] public section

/-! The rank census of the shifted Young tree determines the starting
strict partition. No starting rank, first row or row count is supplied. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

theorem fill_unique (gu : Good u) (gv : Good v) (l : u.length = v.length)
    (e : ∀ d, fill d u = fill d v) : u=v := by
  induction u generalizing v with
  | nil => simpa using l.symm
  | cons a u ih =>
    cases v with
    | nil => simp at l
    | cons b v =>
      have hab : a = b := by
        have ha := (fill_vanish (d:=a) gu).mpr le_rfl
        have hb := (fill_vanish (d:=b) gv).mpr le_rfl
        rw [e a] at ha
        rw [← e b] at hb
        exact le_antisymm ((fill_vanish gv).mp ha) ((fill_vanish gu).mp hb)
      subst b
      have hu := (good_cons.mp gu).2
      have hv := (good_cons.mp gv).2
      have et : ∀ d, fill d u = fill d v := by
        intro d
        cases d with
        | zero => rw [fill_zero hu, fill_zero hv]
        | succ d =>
          have r := e d
          rw [fill,fill] at r
          exact Nat.add_left_cancel r
      exact congrArg (List.cons a) (ih hu hv (by simpa using l) et)

theorem cost_compare (gu : Good u) (gv : Good v) (l : u.length = v.length)
    (hc : ∀ n, census u n = census v n) (d : ℕ) : cost d v ≤ cost d u := by
  have h := (counts (u.length+d) (layer (cost d u) u)).mpr (reach_exact gu d)
  rw [row_census gu gv hc, l, counts] at h
  obtain ⟨t,ht,lt⟩ := h
  exact reach_bound gv ht lt

/-- Words list the row lengths minus one from shortest to longest.
The input census counts legal paths, with multiplicity. -/
theorem shifted_census (gu : Good u) (gv : Good v)
    (hc : ∀ n, census u n = census v n) : u = v := by
  have hz := row_census gu gv hc 0 u.length
  have hl : u.length = v.length := by
    have pos : 0 < freq u.length (layer 0 u) := by simp [layer,freq]
    rw [hz,counts] at pos
    simpa [layer] using
      (show ∃ w ∈ layer 0 v, u.length = w.length from
        pos.imp (fun _ h => ⟨h.1,h.2.symm⟩))
  apply fill_unique gu gv hl
  intro d
  have h := le_antisymm (cost_compare gv gu hl.symm (fun n => (hc n).symm) d)
    (cost_compare gu gv hl hc d)
  exact Nat.add_left_cancel h

end Shift
