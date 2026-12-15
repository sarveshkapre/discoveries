import Cancellation
import Shapes

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

/-- Exact signed error for a unique marked factor with prime cube residual. -/
theorem cube_formula (hw : 1<w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*p^3) (hp : p.Prime) :
    value (w ::ₘ x) = (-1:ℤ)^card x *
      ((x.countPerms:ℤ) + if Occurs p 1 w x then 1 else 0) := by
  obtain ⟨g,hg,hs⟩ := precise (i:=1) (L:=w) hp hx (by rw [he,mul_comm]) hw
  rw [cube_cancel hw hx h he hp hg]
  by_cases hn : g x ≠ 0
  · rw [if_pos (hs.mp hn),(hg.2 hn).1,pow_succ];ring
  rw [if_neg (mt hs.mpr hn),not_ne_iff.mp hn,sub_zero,add_zero]

theorem error_exact (hw : 1<w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*p^3) (hp : p.Prime) :
    |mobiusTop (line (w ::ₘ x))| - (x.countPerms:ℤ) =
      if Occurs p 1 w x then 1 else 0 := by
  change |value (w ::ₘ x)| - _ = _
  rw [cube_formula hw hx h he hp,abs_mul,abs_pow]
  simp only [abs_neg,abs_one,one_pow,one_mul]
  rw [abs_of_nonneg (by split <;> positivity)]
  ring

#print axioms cube_formula
#print axioms error_exact
end
end FactorPoset.Filter
