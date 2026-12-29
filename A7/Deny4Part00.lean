module

public import A7.Filter4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_1_3_12_60 : Ban [lp1, lp3, lp12, lp60] :=
  close prop_1_3_12_60.2 filter_1_3_12_60 (by decide +kernel)

theorem ban_1_3_12_132 : Ban [lp1, lp3, lp12, lp132] :=
  close prop_1_3_12_132.2 filter_1_3_12_132 (by decide +kernel)

theorem ban_1_3_12_195 : Ban [lp1, lp3, lp12, lp195] :=
  close prop_1_3_12_195.2 filter_1_3_12_195 (by decide +kernel)

theorem ban_1_3_12_256 : Ban [lp1, lp3, lp12, lp256] :=
  close prop_1_3_12_256.2 filter_1_3_12_256 (by decide +kernel)

theorem ban_1_3_12_360 : Ban [lp1, lp3, lp12, lp360] :=
  close prop_1_3_12_360.2 filter_1_3_12_360 (by decide +kernel)

theorem ban_1_3_13_60 : Ban [lp1, lp3, lp13, lp60] :=
  close prop_1_3_13_60.2 filter_1_3_13_60 (by decide +kernel)

theorem ban_1_3_13_134 : Ban [lp1, lp3, lp13, lp134] :=
  close prop_1_3_13_134.2 filter_1_3_13_134 (by decide +kernel)

theorem ban_1_3_13_317 : Ban [lp1, lp3, lp13, lp317] :=
  close prop_1_3_13_317.2 filter_1_3_13_317 (by decide +kernel)

theorem ban_1_3_27_195 : Ban [lp1, lp3, lp27, lp195] :=
  close prop_1_3_27_195.2 filter_1_3_27_195 (by decide +kernel)

theorem ban_1_3_27_256 : Ban [lp1, lp3, lp27, lp256] :=
  close prop_1_3_27_256.2 filter_1_3_27_256 (by decide +kernel)

theorem ban_1_3_27_360 : Ban [lp1, lp3, lp27, lp360] :=
  close prop_1_3_27_360.2 filter_1_3_27_360 (by decide +kernel)

theorem ban_1_3_40_60 : Ban [lp1, lp3, lp40, lp60] :=
  close prop_1_3_40_60.2 filter_1_3_40_60 (by decide +kernel)

theorem ban_1_3_40_256 : Ban [lp1, lp3, lp40, lp256] :=
  close prop_1_3_40_256.2 filter_1_3_40_256 (by decide +kernel)

theorem ban_1_3_40_360 : Ban [lp1, lp3, lp40, lp360] :=
  close prop_1_3_40_360.2 filter_1_3_40_360 (by decide +kernel)

theorem ban_1_3_41_317 : Ban [lp1, lp3, lp41, lp317] :=
  close prop_1_3_41_317.2 filter_1_3_41_317 (by decide +kernel)

theorem ban_1_3_60_360 : Ban [lp1, lp3, lp60, lp360] :=
  close prop_1_3_60_360.2 filter_1_3_60_360 (by decide +kernel)

theorem ban_1_3_60_361 : Ban [lp1, lp3, lp60, lp361] :=
  close prop_1_3_60_361.2 filter_1_3_60_361 (by decide +kernel)

theorem ban_1_3_60_420 : Ban [lp1, lp3, lp60, lp420] :=
  close prop_1_3_60_420.2 filter_1_3_60_420 (by decide +kernel)

theorem ban_1_3_60_421 : Ban [lp1, lp3, lp60, lp421] :=
  close prop_1_3_60_421.2 filter_1_3_60_421 (by decide +kernel)

theorem ban_1_3_61_361 : Ban [lp1, lp3, lp61, lp361] :=
  close prop_1_3_61_361.2 filter_1_3_61_361 (by decide +kernel)

theorem ban_1_3_61_362 : Ban [lp1, lp3, lp61, lp362] :=
  close prop_1_3_61_362.2 filter_1_3_61_362 (by decide +kernel)

theorem ban_1_3_61_420 : Ban [lp1, lp3, lp61, lp420] :=
  close prop_1_3_61_420.2 filter_1_3_61_420 (by decide +kernel)

theorem ban_1_3_61_421 : Ban [lp1, lp3, lp61, lp421] :=
  close prop_1_3_61_421.2 filter_1_3_61_421 (by decide +kernel)

theorem ban_1_4_28_196 : Ban [lp1, lp4, lp28, lp196] :=
  close prop_1_4_28_196.2 filter_1_4_28_196 (by decide +kernel)

end A7
