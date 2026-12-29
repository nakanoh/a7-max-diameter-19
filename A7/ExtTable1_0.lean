module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable1_0 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [1, 4, 5, 7, 53, 60, 62] = true := by decide +kernel
theorem extTable1_1 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [63, 64, 67, 68, 150, 152, 154] = true := by decide +kernel
theorem extTable1_2 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [163, 164, 175, 176, 211, 212, 213] = true := by decide +kernel
theorem extTable1_3 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [220, 223, 232, 235, 272, 317, 332] = true := by decide +kernel

end A7
