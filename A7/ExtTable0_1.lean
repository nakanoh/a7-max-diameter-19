module

public import A7.ExtCore

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extTable0_4 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [529, 534, 551, 569, 575, 577, 582] = true := by decide +kernel
theorem extTable0_5 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [622, 644, 670, 672, 680, 683, 704] = true := by decide +kernel
theorem extTable0_6 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [710, 788, 797, 808, 828, 831, 865] = true := by decide +kernel
theorem extTable0_7 : batch case0 [0, 3, 41, 433, 438, 446, 453, 624, 840, 843, 881, 900, 903, 1081, 1086, 1109, 1335, 1442, 1449, 1586, 1877, 1982] [870, 897, 923, 926, 933, 938, 945] = true := by decide +kernel

end A7
