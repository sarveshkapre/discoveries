import A297789RootGrowth
open InitialPermutable.Swap
example : test (.tip 1) (.tip lowerInt) = true := by decide +kernel
example : test (.tip 1) (.tip (lowerInt-1)) = false := by decide +kernel
example : test (.tip 1) (.tip (upperInt+1)) = false := by decide +kernel
example : test (.tip 0) (.tip 0) = false := by decide +kernel
example : val (powerVec 2 1) (0,0,()) = 6 := by decide +kernel
