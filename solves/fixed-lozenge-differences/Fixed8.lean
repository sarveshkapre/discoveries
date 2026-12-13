import AttainableCounting

/- The counting reduction is proved in AttainableCounting. The final numerical
   equality is evaluated by the Lean compiler. -/
namespace OMA.Lozenge.Attainable

theorem fixed8 : Fintype.card (OrbitSet 8 5) = 15271 := by
  rw [orbit_count_rows]
  native_decide

#print axioms fixed8

end OMA.Lozenge.Attainable
