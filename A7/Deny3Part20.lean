module

public import A7.Deny4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_64_364_421 : Ban [lp64, lp364, lp421] :=
  close prop_64_364_421.2 filter_64_364_421 (by decide +kernel)

theorem ban_64_364_785 : Ban [lp64, lp364, lp785] :=
  close prop_64_364_785.2 filter_64_364_785 (by decide +kernel)

theorem ban_64_365_421 : Ban [lp64, lp365, lp421] :=
  close prop_64_365_421.2 filter_64_365_421 (by decide +kernel)

theorem ban_64_365_423 : Ban [lp64, lp365, lp423] :=
  close prop_64_365_423.2 filter_64_365_423 (by decide +kernel)

theorem ban_64_365_428 : Ban [lp64, lp365, lp428] :=
  close prop_64_365_428.2 filter_64_365_428 (by decide +kernel)

theorem ban_64_421_422 : Ban [lp64, lp421, lp422] :=
  close prop_64_421_422.2 filter_64_421_422 (by decide +kernel)

theorem ban_64_421_423 : Ban [lp64, lp421, lp423] :=
  close prop_64_421_423.2 filter_64_421_423 (by decide +kernel)

theorem ban_64_421_424 : Ban [lp64, lp421, lp424] :=
  close prop_64_421_424.2 filter_64_421_424 (by decide +kernel)

theorem ban_64_421_428 : Ban [lp64, lp421, lp428] :=
  close prop_64_421_428.2 filter_64_421_428 (by decide +kernel)

theorem ban_64_421_429 : Ban [lp64, lp421, lp429] :=
  close prop_64_421_429.2 filter_64_421_429 (by decide +kernel)

theorem ban_64_1217_1579 : Ban [lp64, lp1217, lp1579] :=
  close prop_64_1217_1579.2 filter_64_1217_1579 (by decide +kernel)

theorem ban_73_74_90 : Ban [lp73, lp74, lp90] :=
  close prop_73_74_90.2 filter_73_74_90 (by decide +kernel)

theorem part_73_90_152_100 : Block [lp73, lp90, lp152] 0x8000000000000000000800000000000000000004000000000000000001000000040000000 :=
  chunk _ [
    patch 30 30 740040 1426824 ban_3_152_162_271,
    patch 60 60 1745688 1745688 ban_3_152_162_271,
    patch 134 134 1661016 1717072 ban_3_152_162_271,
    patch 215 291 1754760 1754760 ban_73_90_152_215] _ (by decide +kernel) (by decide +kernel)

theorem ban_73_90_152 : Ban [lp73, lp90, lp152] :=
  close prop_73_90_152.2 (filter_73_90_152.join part_73_90_152_100) (by decide +kernel)

theorem ban_73_90_155 : Ban [lp73, lp90, lp155] :=
  close prop_73_90_155.2 filter_73_90_155 (by decide +kernel)

theorem ban_73_90_493 : Ban [lp73, lp90, lp493] :=
  close prop_73_90_493.2 filter_73_90_493 (by decide +kernel)

theorem ban_73_90_635 : Ban [lp73, lp90, lp635] :=
  close prop_73_90_635.2 filter_73_90_635 (by decide +kernel)

theorem ban_73_90_713 : Ban [lp73, lp90, lp713] :=
  close prop_73_90_713.2 filter_73_90_713 (by decide +kernel)

theorem ban_73_93_104 : Ban [lp73, lp93, lp104] :=
  close prop_73_93_104.2 filter_73_93_104 (by decide +kernel)

theorem ban_73_422_1175 : Ban [lp73, lp422, lp1175] :=
  close prop_73_422_1175.2 filter_73_422_1175 (by decide +kernel)

theorem ban_73_422_1234 : Ban [lp73, lp422, lp1234] :=
  close prop_73_422_1234.2 filter_73_422_1234 (by decide +kernel)

theorem ban_73_558_691 : Ban [lp73, lp558, lp691] :=
  close prop_73_558_691.2 filter_73_558_691 (by decide +kernel)

end A7
