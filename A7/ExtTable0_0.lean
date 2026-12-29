module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable0_0 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [30, 68, 77, 104, 107, 118, 140] = true := by decide +kernel
theorem extTable0_1 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [143, 145, 200, 221, 226, 280, 283] = true := by decide +kernel
theorem extTable0_2 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [328, 347, 368, 377, 382, 388, 391] = true := by decide +kernel
theorem extTable0_3 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [460, 463, 472, 475, 512, 515, 523] = true := by decide +kernel

end A7
