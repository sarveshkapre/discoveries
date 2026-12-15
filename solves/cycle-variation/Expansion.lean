import Positions
namespace NestedCut.Four
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


lemma ipAV (F : RealRule) : ip (A F) (V F) = ip (A F) (D F) := by
  rw [ip_symm (A F) (D F)]
  exact perm4123 (fun p => spin (D F p) * spin (A F p))

lemma ipAT (F : RealRule) : ip (A F) (T F) = ip (A F) (C F) := by
  rw [ip_symm (A F) (C F)]
  exact perm1423 (fun p => spin (C F p) * spin (A F p))

lemma ipYB (F : RealRule) : ip (Y F) (B F) = ip (A F) (D F) := by
  exact perm3124 (fun p => spin (A F p) * spin (D F p))

lemma ipYV (F : RealRule) : ip (Y F) (V F) = ip (C F) (D F) := by
  exact perm3412 (fun p => spin (C F p) * spin (D F p))

lemma ipYT (F : RealRule) : ip (Y F) (T F) = ip (B F) (D F) := by
  exact perm3142 (fun p => spin (B F p) * spin (D F p))

lemma ipZB (F : RealRule) : ip (Z F) (B F) = ip (A F) (C F) := by
  exact perm1324 (fun p => spin (A F p) * spin (C F p))

lemma ipZV (F : RealRule) : ip (Z F) (V F) = ip (B F) (D F) := by
  rw [ip_symm (B F) (D F)]
  exact perm4132 (fun p => spin (D F p) * spin (B F p))

lemma ipZT (F : RealRule) : ip (Z F) (T F) = ip (B F) (C F) := by
  exact perm1342 (fun p => spin (B F p) * spin (C F p))

def mix (F : RealRule) (s i j k : ℝ) : ℝ :=
  spin (F i j k) + spin (F k i j) + s * spin (F i k j)

def form (F : RealRule) (s : ℝ) : ℝ :=
  ip (A F) (B F) + ip (C F) (D F) + 2 * ip (A F) (D F) +
    s^2 * ip (B F) (C F) + 2 * s * (ip (A F) (C F) + ip (B F) (D F))

theorem expansion {F : RealRule} (hf : BorelRule F) (s : ℝ) :
    energy (mix F s) = form F s := by
  have row1 := ((prodInt (mA hf) (mB hf)).add (prodInt (mA hf) (mV hf))).add
    ((prodInt (mA hf) (mT hf)).scale s)
  have row2 := ((prodInt (mY hf) (mB hf)).add (prodInt (mY hf) (mV hf))).add
    ((prodInt (mY hf) (mT hf)).scale s)
  have row3 := ((prodInt (mZ hf) (mB hf)).add (prodInt (mZ hf) (mV hf))).add
    ((prodInt (mZ hf) (mT hf)).scale s)
  have h := ((row1.add row2).add (row3.scale s)).congr (g:=quad (mix F s))
    (by intro p; unfold quad mix A Y Z B V T; ring)
  rw [← energy_eq h.int, h.eq, ipAV, ipAT, ipYB, ipYV, ipYT, ipZB, ipZV, ipZT]
  unfold form
  ring

end
end NestedCut.Four
