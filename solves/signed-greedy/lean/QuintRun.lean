import QuintData

/-! All row computations use kernel reduction. -/
namespace SignedGreedy.Quint
set_option maxHeartbeats 80000000
set_option maxRecDepth 16384

theorem restart_verified : restartPlan.check := by decide +kernel
theorem start_verified : startPlan.check := by decide +kernel
theorem restart_disjoint : Lane.disjoint restartPlan.choices := by decide +kernel
theorem start_disjoint : Lane.disjoint startPlan.choices := by decide +kernel

end SignedGreedy.Quint
