module

public import ExactUpperBudget

@[expose] public section

namespace A369819

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem upper_9 : ValidUpperRow 9 := by decide

end A369819

#print axioms A369819.upper_9
