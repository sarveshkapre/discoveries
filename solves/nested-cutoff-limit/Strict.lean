import Eliminate
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.ZMod.Basic

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

lemma mod11 : ∀ x y : ZMod 11, pv x y = 0 → x = 0 ∧ y = 0 := by
  decide +kernel

lemma no_rat (q : ℚ) : pv (q:ℝ) 1 ≠ 0 := by
  intro h
  have h0 : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have g : pv (q.num:ℝ) (q.den:ℝ) = 0 := by
    rw [Rat.cast_def] at h
    unfold pv at *
    field_simp at h
    linarith only [h]
  have y : pv q.num (q.den:ℤ) = 0 := by
    unfold pv at *
    exact_mod_cast g
  have b : pv (q.num : ZMod 11) (q.den : ZMod 11) = 0 := by
    have a := congrArg (Int.cast (R:=ZMod 11)) y
    unfold pv at *
    push_cast at a
    exact a
  obtain ⟨l,r⟩ := mod11 _ _ b
  have hq : 11 ∣ q.num.natAbs := Int.natAbs_dvd_natAbs.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp l)
  have d := Nat.dvd_gcd hq ((ZMod.natCast_eq_zero_iff _ _).mp r)
  rw [q.reduced.gcd_eq_one] at d
  exact (by decide : ¬ (11 : ℕ) ∣ 1) d

theorem irrational : Irrational (sSup scores) := by
  obtain ⟨r,c,u,o,h,e,_,_,_⟩ := best
  have ex : scores.Nonempty := ⟨_,_,_,included widths24,by rw [width24]; decide,rfl⟩
  rw [e.csSup_eq ex]
  rintro ⟨q,hq⟩
  apply no_rat (16*q-12)
  push_cast
  rw [hq]
  exact eliminate o h

theorem strict {n : ℕ} {f : Rule} (hn : 0 < n) (g : Family n f) :
    (literal f n:ℝ)/(n:ℝ)^4 < sSup scores := by
  have hx : (literal f n:ℝ)/(n:ℝ)^4 ∈ scores := ⟨n,f,g,hn,rfl⟩
  obtain ⟨_,_,_,_,_,e,_,_,_⟩ := best
  apply lt_of_le_of_ne (le_csSup ⟨_,e.1⟩ hx)
  intro h
  apply irrational
  exact ⟨(literal f n:ℚ)/(n:ℚ)^4,by push_cast; exact h⟩

#print axioms mod11
#print axioms irrational
#print axioms strict

end
end NestedCut.Unequal.Sharp
