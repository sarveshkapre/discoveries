import AttainableCounting

/- The counting reduction is proved in AttainableCounting. The final numerical
   equality is evaluated by the Lean compiler. -/
namespace OMA.Lozenge.Attainable

theorem fixed38 : Fintype.card (OrbitSet 38 5) = 1324313756186 := by
  rw [orbit_count_rows]
  native_decide

#print axioms fixed38

end OMA.Lozenge.Attainable
