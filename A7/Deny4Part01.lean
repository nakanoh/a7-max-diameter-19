module

public import A7.Filter4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_1_4_28_361 : Ban [lp1, lp4, lp28, lp361] :=
  close prop_1_4_28_361.2 filter_1_4_28_361 (by decide +kernel)

theorem ban_1_4_61_361 : Ban [lp1, lp4, lp61, lp361] :=
  close prop_1_4_61_361.2 filter_1_4_61_361 (by decide +kernel)

theorem ban_1_4_61_420 : Ban [lp1, lp4, lp61, lp420] :=
  close prop_1_4_61_420.2 filter_1_4_61_420 (by decide +kernel)

theorem ban_1_12_60_360 : Ban [lp1, lp12, lp60, lp360] :=
  close prop_1_12_60_360.2 filter_1_12_60_360 (by decide +kernel)

theorem ban_1_12_60_372 : Ban [lp1, lp12, lp60, lp372] :=
  close prop_1_12_60_372.2 filter_1_12_60_372 (by decide +kernel)

theorem ban_1_12_60_780 : Ban [lp1, lp12, lp60, lp780] :=
  close prop_1_12_60_780.2 filter_1_12_60_780 (by decide +kernel)

theorem ban_1_12_60_840 : Ban [lp1, lp12, lp60, lp840] :=
  close prop_1_12_60_840.2 filter_1_12_60_840 (by decide +kernel)

theorem ban_1_12_61_360 : Ban [lp1, lp12, lp61, lp360] :=
  close prop_1_12_61_360.2 filter_1_12_61_360 (by decide +kernel)

theorem ban_1_12_61_372 : Ban [lp1, lp12, lp61, lp372] :=
  close prop_1_12_61_372.2 filter_1_12_61_372 (by decide +kernel)

theorem ban_1_12_61_782 : Ban [lp1, lp12, lp61, lp782] :=
  close prop_1_12_61_782.2 filter_1_12_61_782 (by decide +kernel)

theorem ban_1_12_61_840 : Ban [lp1, lp12, lp61, lp840] :=
  close prop_1_12_61_840.2 filter_1_12_61_840 (by decide +kernel)

theorem ban_1_12_73_372 : Ban [lp1, lp12, lp73, lp372] :=
  close prop_1_12_73_372.2 filter_1_12_73_372 (by decide +kernel)

theorem ban_1_12_73_794 : Ban [lp1, lp12, lp73, lp794] :=
  close prop_1_12_73_794.2 filter_1_12_73_794 (by decide +kernel)

theorem ban_1_12_73_840 : Ban [lp1, lp12, lp73, lp840] :=
  close prop_1_12_73_840.2 filter_1_12_73_840 (by decide +kernel)

theorem ban_3_8_12_195 : Ban [lp3, lp8, lp12, lp195] :=
  close prop_3_8_12_195.2 filter_3_8_12_195 (by decide +kernel)

theorem ban_3_8_12_207 : Ban [lp3, lp8, lp12, lp207] :=
  close prop_3_8_12_207.2 filter_3_8_12_207 (by decide +kernel)

theorem ban_3_8_12_271 : Ban [lp3, lp8, lp12, lp271] :=
  close prop_3_8_12_271.2 filter_3_8_12_271 (by decide +kernel)

theorem ban_3_8_12_283 : Ban [lp3, lp8, lp12, lp283] :=
  close prop_3_8_12_283.2 filter_3_8_12_283 (by decide +kernel)

theorem ban_3_8_12_319 : Ban [lp3, lp8, lp12, lp319] :=
  close prop_3_8_12_319.2 filter_3_8_12_319 (by decide +kernel)

theorem ban_3_8_13_152 : Ban [lp3, lp8, lp13, lp152] :=
  close prop_3_8_13_152.2 filter_3_8_13_152 (by decide +kernel)

theorem ban_3_8_13_317 : Ban [lp3, lp8, lp13, lp317] :=
  close prop_3_8_13_317.2 filter_3_8_13_317 (by decide +kernel)

theorem ban_3_8_13_328 : Ban [lp3, lp8, lp13, lp328] :=
  close prop_3_8_13_328.2 filter_3_8_13_328 (by decide +kernel)

theorem ban_3_8_144_1903 : Ban [lp3, lp8, lp144, lp1903] :=
  close prop_3_8_144_1903.2 filter_3_8_144_1903 (by decide +kernel)

theorem ban_3_8_144_2008 : Ban [lp3, lp8, lp144, lp2008] :=
  close prop_3_8_144_2008.2 filter_3_8_144_2008 (by decide +kernel)

end A7
