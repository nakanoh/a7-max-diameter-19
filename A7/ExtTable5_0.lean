module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable5_0 : batch case5 [0, 3, 13, 1284] [1355, 1772, 2131] = true := by decide +kernel

end A7
