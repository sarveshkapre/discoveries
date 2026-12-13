import AttainableCounting

/- The counting reduction is proved in AttainableCounting. The final numerical
   equality is evaluated by the Lean compiler. -/
namespace OMA.Lozenge.Attainable

theorem fixed34 : Fintype.card (OrbitSet 34 5) = 420273319904 := by
  rw [orbit_count_rows]
  native_decide

#print axioms fixed34

end OMA.Lozenge.Attainable
