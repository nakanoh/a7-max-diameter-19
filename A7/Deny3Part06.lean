module

public import A7.Deny4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_1_63_428 : Ban [lp1, lp63, lp428] :=
  close prop_1_63_428.2 filter_1_63_428 (by decide +kernel)

theorem ban_1_63_1212 : Ban [lp1, lp63, lp1212] :=
  close prop_1_63_1212.2 filter_1_63_1212 (by decide +kernel)

theorem ban_1_63_1575 : Ban [lp1, lp63, lp1575] :=
  close prop_1_63_1575.2 filter_1_63_1575 (by decide +kernel)

theorem ban_1_63_1936 : Ban [lp1, lp63, lp1936] :=
  close prop_1_63_1936.2 filter_1_63_1936 (by decide +kernel)

theorem ban_1_64_145 : Ban [lp1, lp64, lp145] :=
  close prop_1_64_145.2 filter_1_64_145 (by decide +kernel)

theorem ban_1_64_227 : Ban [lp1, lp64, lp227] :=
  close prop_1_64_227.2 filter_1_64_227 (by decide +kernel)

theorem ban_1_64_238 : Ban [lp1, lp64, lp238] :=
  close prop_1_64_238.2 filter_1_64_238 (by decide +kernel)

theorem ban_1_64_364 : Ban [lp1, lp64, lp364] :=
  close prop_1_64_364.2 filter_1_64_364 (by decide +kernel)

theorem ban_1_64_365 : Ban [lp1, lp64, lp365] :=
  close prop_1_64_365.2 filter_1_64_365 (by decide +kernel)

theorem ban_1_64_420 : Ban [lp1, lp64, lp420] :=
  close prop_1_64_420.2 filter_1_64_420 (by decide +kernel)

theorem ban_1_64_421 : Ban [lp1, lp64, lp421] :=
  close prop_1_64_421.2 filter_1_64_421 (by decide +kernel)

theorem ban_1_64_423 : Ban [lp1, lp64, lp423] :=
  close prop_1_64_423.2 filter_1_64_423 (by decide +kernel)

theorem ban_1_64_424 : Ban [lp1, lp64, lp424] :=
  close prop_1_64_424.2 filter_1_64_424 (by decide +kernel)

theorem ban_1_64_425 : Ban [lp1, lp64, lp425] :=
  close prop_1_64_425.2 filter_1_64_425 (by decide +kernel)

theorem ban_1_64_428 : Ban [lp1, lp64, lp428] :=
  close prop_1_64_428.2 filter_1_64_428 (by decide +kernel)

theorem ban_1_64_1577 : Ban [lp1, lp64, lp1577] :=
  close prop_1_64_1577.2 filter_1_64_1577 (by decide +kernel)

theorem part_1_73_372_100 : Block [lp1, lp73, lp372] 0x7000000000000000007000000000007000 :=
  chunk _ [
    patch 12 12 1754760 1754760 ban_1_12_73_372,
    patch 13 13 1267336 1468040 ban_1_12_73_372,
    patch 14 14 1468040 1267336 ban_1_12_73_372,
    patch 60 60 1753808 1754200 ban_1_12_73_840,
    patch 61 61 1266384 1467480 ban_1_12_73_840,
    patch 62 62 1467088 1266776 ban_1_12_73_840,
    patch 132 132 1525328 1525328 ban_1_12_73_840,
    patch 133 133 1238608 1238608 ban_1_12_73_840,
    patch 134 134 1726032 1726032 ban_1_12_73_840] _ (by decide +kernel) (by decide +kernel)

theorem ban_1_73_372 : Ban [lp1, lp73, lp372] :=
  close prop_1_73_372.2 (filter_1_73_372.join part_1_73_372_100) (by decide +kernel)

theorem part_1_73_422_100 : Block [lp1, lp73, lp422] 0x7000000000000000 :=
  chunk _ [
    patch 60 60 1753808 1754200 ban_1_12_73_794,
    patch 61 61 1266384 1467480 ban_1_12_73_794,
    patch 62 62 1467088 1266776 ban_1_12_73_794] _ (by decide +kernel) (by decide +kernel)

theorem ban_1_73_422 : Ban [lp1, lp73, lp422] :=
  close prop_1_73_422.2 (filter_1_73_422.join part_1_73_422_100) (by decide +kernel)

theorem ban_1_73_432 : Ban [lp1, lp73, lp432] :=
  close prop_1_73_432.2 filter_1_73_432 (by decide +kernel)

theorem ban_1_372_432 : Ban [lp1, lp372, lp432] :=
  close prop_1_372_432.2 filter_1_372_432 (by decide +kernel)

theorem ban_1_372_840 : Ban [lp1, lp372, lp840] :=
  close prop_1_372_840.2 filter_1_372_840 (by decide +kernel)

theorem ban_1_432_480 : Ban [lp1, lp432, lp480] :=
  close prop_1_432_480.2 filter_1_432_480 (by decide +kernel)

theorem ban_1_432_481 : Ban [lp1, lp432, lp481] :=
  close prop_1_432_481.2 filter_1_432_481 (by decide +kernel)

theorem part_3_8_12_100 : Block [lp3, lp8, lp12] 0x10000080000000000000000000000000000000000000000000000000000000000000000000000000000000000080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000080000000080080000000000000008008000000000000000000000000000000000000000000000000 :=
  chunk _ [
    patch 195 195 1754760 1754760 ban_3_8_12_195,
    patch 207 207 1754760 1754760 ban_3_8_12_207,
    patch 271 340 1754760 1754760 ban_3_8_12_271,
    patch 283 283 1754760 1754760 ban_3_8_12_283,
    patch 319 319 1754760 1754760 ban_3_8_12_319,
    patch 1515 1515 1754753 1754753 ban_3_8_12_195,
    patch 1527 1527 1754753 1754753 ban_3_8_12_207,
    patch 1891 2260 1754753 1754753 ban_3_8_12_271,
    patch 1903 1903 1754753 1754753 ban_3_8_12_283,
    patch 2239 2239 1754753 1754753 ban_3_8_12_319] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_8_12 : Ban [lp3, lp8, lp12] :=
  close prop_3_8_12.2 (filter_3_8_12.join part_3_8_12_100) (by decide +kernel)

end A7
