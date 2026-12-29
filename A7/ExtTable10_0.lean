module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable10_0 : batch case10 [0, 3, 520, 1825] [8, 268, 367, 1177] = true := by decide +kernel

end A7
