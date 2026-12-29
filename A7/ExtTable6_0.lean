module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable6_0 : batch case6 [0, 3, 13, 1345] [296, 368, 377, 388, 391, 1189] = true := by decide +kernel

end A7
