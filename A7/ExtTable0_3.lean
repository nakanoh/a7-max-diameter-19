module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable0_12 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [1405, 1410, 1414, 1421, 1426, 1436, 1518] = true := by decide +kernel
theorem extTable0_13 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [1532, 1535, 1554, 1576, 1579, 1612, 1640] = true := by decide +kernel
theorem extTable0_14 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [1643, 1648, 1672, 1675, 1700, 1710, 1714] = true := by decide +kernel
theorem extTable0_15 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [1721, 1726, 1733, 1738, 1760, 1775, 1781] = true := by decide +kernel

end A7
