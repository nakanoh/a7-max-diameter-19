module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable1_4 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [361, 365, 370, 420, 423, 428, 431] = true := by decide +kernel
theorem extTable1_5 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [435, 446, 464, 467, 473, 478, 493] = true := by decide +kernel
theorem extTable1_6 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [496, 498, 506, 511, 514, 517, 522] = true := by decide +kernel
theorem extTable1_7 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [532, 554, 560, 561, 565, 570, 580] = true := by decide +kernel

end A7
