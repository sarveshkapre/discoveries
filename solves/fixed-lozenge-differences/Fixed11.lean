import AttainableCounting

/- The counting reduction is proved in AttainableCounting. The final numerical
   equality is evaluated by the Lean compiler. -/
namespace OMA.Lozenge.Attainable

theorem fixed11 : Fintype.card (OrbitSet 11 5) = 1482656 := by
  rw [orbit_count_rows]
  native_decide

#print axioms fixed11

end OMA.Lozenge.Attainable
