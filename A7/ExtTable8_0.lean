module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable8_0 : batch case8 [0, 3, 438, 1442] [529, 2059] = true := by decide +kernel

end A7
