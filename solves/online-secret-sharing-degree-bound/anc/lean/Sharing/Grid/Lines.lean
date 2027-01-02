import Sharing.Model.Families
import Mathlib.Data.ZMod.Basic

/-! # Coordinate lines between parallel classes

There are k + 2 directions. In address coordinates, the first direction
does not move. The last direction joins consecutive layers.
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ}

abbrev Address (k h : ℕ) := (Fin k → ZMod h) × ZMod h
abbrev Site (r k h : ℕ) := Fin r × Address k h
abbrev Direction (k : ℕ) := Option (Option (Fin k))

/-- The point in color i of the line with base x and direction j
has address x + shift j i. -/
def shift : Direction k → ZMod h → Address k h
  | none, _ => 0
  | some none, t => (0,t)
  | some (some j), t => (fun l ↦ if l = j then t else 0,0)

@[simp] theorem shift_zero (j : Direction k) : shift j (0 : ZMod h) = 0 := by
  rcases j with _|(_|u) <;> ext <;> simp [shift]

theorem shift_sub (j : Direction k) (s t : ZMod h) : shift j (t-s) = shift j t - shift j s := by
  rcases j with _|(_|u) <;> ext <;> simp [shift]
  split <;> simp

theorem shift_injective {t : ZMod h} (u : t ≠ 0) :
    Function.Injective (fun j : Direction k ↦ shift j t) := by
  rintro (_|(_|i)) (_|(_|j)) e <;> try rfl
  · exact False.elim (u (congrArg Prod.snd e).symm)
  · exact False.elim (u (by simpa [shift] using (congrFun (congrArg Prod.fst e) j).symm))
  · exact False.elim (u (congrArg Prod.snd e))
  · exact False.elim (u (congrArg Prod.snd e))
  · exact False.elim (u (by simpa [shift] using congrFun (congrArg Prod.fst e) i))
  · exact False.elim (u (congrArg Prod.snd e).symm)
  · by_cases m : i = j
    · rw [m]
    · exact False.elim (u (by simpa [shift,m] using congrFun (congrArg Prod.fst e) i))

theorem address_count (k h : ℕ) [NeZero h] : Fintype.card (Address k h) = h^(k+1) := by
  simp [Address,ZMod.card,pow_succ]

theorem site_count (r k h : ℕ) [NeZero h] : Fintype.card (Site r k h) = r*h^(k+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,address_count]

variable (e : Site r k h ≃ Fin n)

def line (x : Address k h) (j : Direction k) : Edge n :=
  univ.image fun i : Fin r ↦ e (i,x + shift j i.val)

def grid [NeZero h] : Family n := univ.image fun p : Address k h × Direction k ↦ line e p.1 p.2

@[simp] theorem in_line {i : Fin r} {x y : Address k h} {j : Direction k} :
    e (i,y) ∈ line e x j ↔ y = x + shift j i.val := by
  simp [line, eq_comm]

@[simp] theorem in_grid [NeZero h] {g : Edge n} :
    g ∈ grid e ↔ ∃ x j, g = line e x j := by
  simp [grid,eq_comm]

theorem size (x : Address k h) (j : Direction k) : #(line e x j) = r := by
  rw [line,card_image_of_injective]
  · simp
  exact fun i l he ↦ congrArg Prod.fst (e.injective he)

end
end Layered
