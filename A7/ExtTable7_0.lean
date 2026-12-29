module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable7_0 : batch case7 [0, 3, 68, 71, 372] [222, 234, 286, 647, 707, 852, 1916] = true := by decide +kernel
theorem extTable7_1 : batch case7 [0, 3, 68, 71, 372] [1919, 2276] = true := by decide +kernel

end A7
