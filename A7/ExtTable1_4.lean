module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable1_16 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [1156, 1159, 1160, 1189, 1194, 1213, 1218] = true := by decide +kernel
theorem extTable1_17 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [1219, 1250, 1257, 1296, 1298, 1299, 1300] = true := by decide +kernel
theorem extTable1_18 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [1303, 1304, 1305, 1307, 1357, 1358, 1360] = true := by decide +kernel
theorem extTable1_19 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [1361, 1362, 1363, 1365, 1366, 1401, 1405] = true := by decide +kernel

end A7
