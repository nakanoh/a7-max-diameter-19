module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable1_12 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [825, 830, 837, 855, 865, 870, 883] = true := by decide +kernel
theorem extTable1_13 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [893, 914, 926, 931, 934, 941, 946] = true := by decide +kernel
theorem extTable1_14 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [952, 955, 980, 983, 985, 990, 1000] = true := by decide +kernel
theorem extTable1_15 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [1003, 1037, 1042, 1048, 1057, 1062, 1152] = true := by decide +kernel

end A7
