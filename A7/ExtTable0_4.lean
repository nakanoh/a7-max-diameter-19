module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable0_16 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [1786, 1891, 1948, 1951, 1955, 2039, 2059] = true := by decide +kernel
theorem extTable0_17 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [2263, 2320, 2459] = true := by decide +kernel

end A7
