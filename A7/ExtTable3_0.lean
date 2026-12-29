module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable3_0 : batch case3 [0, 3, 157, 162, 229, 375, 384, 387, 516, 1105] [13, 17, 28, 31, 43, 132, 133] = true := by decide +kernel
theorem extTable3_1 : batch case3 [0, 3, 157, 162, 229, 375, 384, 387, 516, 1105] [135, 144, 147, 195, 201, 207, 222] = true := by decide +kernel
theorem extTable3_2 : batch case3 [0, 3, 157, 162, 229, 375, 384, 387, 516, 1105] [361, 376, 400, 444, 507, 781, 790] = true := by decide +kernel

end A7
