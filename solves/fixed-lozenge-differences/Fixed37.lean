import AttainableCounting

/- The counting reduction is proved in AttainableCounting. The final numerical
   equality is evaluated by the Lean compiler. -/
namespace OMA.Lozenge.Attainable

theorem fixed37 : Fintype.card (OrbitSet 37 5) = 1006285011686 := by
  rw [orbit_count_rows]
  native_decide

#print axioms fixed37

end OMA.Lozenge.Attainable
