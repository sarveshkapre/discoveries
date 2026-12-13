import AttainableCounting

/- The counting reduction is proved in AttainableCounting. The final numerical
   equality is evaluated by the Lean compiler. -/
namespace OMA.Lozenge.Attainable

theorem fixed35 : Fintype.card (OrbitSet 35 5) = 567161428462 := by
  rw [orbit_count_rows]
  native_decide

#print axioms fixed35

end OMA.Lozenge.Attainable
