module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable9_0 : batch case9 [0, 3, 439, 1801] [268, 2008] = true := by decide +kernel

end A7
