module

public import A7.Filter4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_3_13_47_152 : Ban [lp3, lp13, lp47, lp152] :=
  close prop_3_13_47_152.2 filter_3_13_47_152 (by decide +kernel)

theorem ban_3_60_361_422 : Ban [lp3, lp60, lp361, lp422] :=
  close prop_3_60_361_422.2 filter_3_60_361_422 (by decide +kernel)

theorem ban_3_60_421_422 : Ban [lp3, lp60, lp421, lp422] :=
  close prop_3_60_421_422.2 filter_3_60_421_422 (by decide +kernel)

theorem ban_3_61_362_422 : Ban [lp3, lp61, lp362, lp422] :=
  close prop_3_61_362_422.2 filter_3_61_362_422 (by decide +kernel)

theorem ban_3_61_421_422 : Ban [lp3, lp61, lp421, lp422] :=
  close prop_3_61_421_422.2 filter_3_61_421_422 (by decide +kernel)

theorem ban_3_152_162_169 : Ban [lp3, lp152, lp162, lp169] :=
  close prop_3_152_162_169.2 filter_3_152_162_169 (by decide +kernel)

theorem ban_3_152_162_222 : Ban [lp3, lp152, lp162, lp222] :=
  close prop_3_152_162_222.2 filter_3_152_162_222 (by decide +kernel)

theorem ban_3_152_162_271 : Ban [lp3, lp152, lp162, lp271] :=
  close prop_3_152_162_271.2 filter_3_152_162_271 (by decide +kernel)

theorem ban_3_152_169_283 : Ban [lp3, lp152, lp169, lp283] :=
  close prop_3_152_169_283.2 filter_3_152_169_283 (by decide +kernel)

theorem ban_3_152_222_328 : Ban [lp3, lp152, lp222, lp328] :=
  close prop_3_152_222_328.2 filter_3_152_222_328 (by decide +kernel)

theorem ban_73_90_152_215 : Ban [lp73, lp90, lp152, lp215] :=
  close prop_73_90_152_215.2 filter_73_90_152_215 (by decide +kernel)

end A7
