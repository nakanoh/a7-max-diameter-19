module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable1_24 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [2159, 2243, 2300, 2387, 2398, 2446, 2507] = true := by decide +kernel

end A7
