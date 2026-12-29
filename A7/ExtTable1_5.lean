module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable1_20 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [1410, 1520, 1522, 1523, 1544, 1578, 1601] = true := by decide +kernel
theorem extTable1_21 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [1607, 1659, 1664, 1675, 1697, 1703, 1712] = true := by decide +kernel
theorem extTable1_22 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [1721, 1722, 1780, 1906, 1940, 1943, 1967] = true := by decide +kernel
theorem extTable1_23 : batch case1 [0, 3, 8, 61, 65, 66, 412, 665, 773, 1024, 1297, 1302, 1356, 1359, 1669, 1674, 1776, 1779] [2021, 2026, 2063, 2074, 2084, 2087, 2098] = true := by decide +kernel

end A7
