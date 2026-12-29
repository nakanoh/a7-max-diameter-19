module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable4_0 : batch case4 [0, 3, 63, 512, 515, 575, 780, 1374, 1778, 1848, 2208, 2211] [296, 299, 356, 368, 428, 1164, 1167] = true := by decide +kernel
theorem extTable4_1 : batch case4 [0, 3, 63, 512, 515, 575, 780, 1374, 1778, 1848, 2208, 2211] [1527, 2033, 2383] = true := by decide +kernel

end A7
