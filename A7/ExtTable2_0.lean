module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable2_0 : batch case2 [0, 3, 8, 61, 65, 66, 1297, 1302, 1356, 1359, 1669, 1776] [1, 4, 5, 7, 60, 62, 63] = true := by decide +kernel
theorem extTable2_1 : batch case2 [0, 3, 8, 61, 65, 66, 1297, 1302, 1356, 1359, 1669, 1776] [64, 67, 68, 361, 420, 423, 781] = true := by decide +kernel
theorem extTable2_2 : batch case2 [0, 3, 8, 61, 65, 66, 1297, 1302, 1356, 1359, 1669, 1776] [1299, 1303, 1360, 1362] = true := by decide +kernel

end A7
