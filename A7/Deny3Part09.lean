module

public import A7.Deny4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_3_12_903 : Ban [lp3, lp12, lp903] :=
  close prop_3_12_903.2 filter_3_12_903 (by decide +kernel)

theorem ban_3_12_964 : Ban [lp3, lp12, lp964] :=
  close prop_3_12_964.2 filter_3_12_964 (by decide +kernel)

theorem ban_3_12_967 : Ban [lp3, lp12, lp967] :=
  close prop_3_12_967.2 filter_3_12_967 (by decide +kernel)

theorem ban_3_12_985 : Ban [lp3, lp12, lp985] :=
  close prop_3_12_985.2 filter_3_12_985 (by decide +kernel)

theorem ban_3_12_990 : Ban [lp3, lp12, lp990] :=
  close prop_3_12_990.2 filter_3_12_990 (by decide +kernel)

theorem ban_3_12_997 : Ban [lp3, lp12, lp997] :=
  close prop_3_12_997.2 filter_3_12_997 (by decide +kernel)

theorem ban_3_12_1002 : Ban [lp3, lp12, lp1002] :=
  close prop_3_12_1002.2 filter_3_12_1002 (by decide +kernel)

theorem ban_3_12_1345 : Ban [lp3, lp12, lp1345] :=
  close prop_3_12_1345.2 filter_3_12_1345 (by decide +kernel)

theorem ban_3_12_1357 : Ban [lp3, lp12, lp1357] :=
  close prop_3_12_1357.2 filter_3_12_1357 (by decide +kernel)

theorem part_3_12_2132_100 : Block [lp3, lp12, lp2132] 0x90090090000000000000000000000000000000000000000000000000000000000000000000000000000000000090090090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090090090000000090090090000000000000000000000000000000000000000000000000000000000000000 :=
  chunk _ [
    patch 256 316 1450547 479514 ban_1_3_61_361,
    patch 259 259 1174033 1174082 ban_3_12_144_1879,
    patch 268 268 1149841 649796 ban_3_12_144_1879,
    patch 271 340 1754760 1754760 ban_3_12_271_2132,
    patch 280 331 1746696 1746696 ban_3_12_271_2132,
    patch 283 283 1754760 1754760 ban_3_12_283_2132,
    patch 319 319 879137 1154370 ban_3_12_63_1888,
    patch 328 328 854945 630084 ban_3_12_63_1888,
    patch 343 343 1525384 1525384 ban_3_12_283_2492,
    patch 1876 2236 1221150 189210 ban_1_3_61_361,
    patch 1879 1879 649740 1149834 ban_3_12_63_1888,
    patch 1888 1888 625548 625548 ban_3_12_63_1888,
    patch 1891 2260 1517313 1517313 ban_3_12_271_2132,
    patch 1900 2251 1525377 1525377 ban_3_12_271_2132,
    patch 1903 1903 1754753 1754753 ban_3_12_283_2492,
    patch 2239 2239 944650 1170442 ban_3_12_144_1879,
    patch 2248 2248 920458 646156 ban_3_12_144_1879,
    patch 2263 2263 1525377 1525377 ban_3_12_283_2132] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_12_2132 : Ban [lp3, lp12, lp2132] :=
  close prop_3_12_2132.2 (filter_3_12_2132.join part_3_12_2132_100) (by decide +kernel)

theorem part_3_13_47_100 : Block [lp3, lp13, lp47] 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000100000000000000000000000000000000000000 :=
  chunk _ [
    patch 152 288 1754760 1754760 ban_3_13_47_152,
    patch 1172 1908 1754753 1754753 ban_3_13_47_152] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_13_47 : Ban [lp3, lp13, lp47] :=
  close prop_3_13_47.2 (filter_3_13_47.join part_3_13_47_100) (by decide +kernel)

theorem part_3_13_60_100 : Block [lp3, lp13, lp60] 0x80040005006 :=
  chunk _ [
    patch 1 2 1754760 1754760 ban_1_3_13_60,
    patch 12 12 1754760 1754760 ban_3_12_13_60,
    patch 14 14 670600 645512 ban_3_12_30_343,
    patch 30 30 641928 641928 ban_3_8_13_328,
    patch 43 43 646408 928648 ban_3_8_12_207] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_13_60 : Ban [lp3, lp13, lp60] :=
  close prop_3_13_60.2 (filter_3_13_60.join part_3_13_60_100) (by decide +kernel)

theorem ban_3_13_62 : Ban [lp3, lp13, lp62] :=
  close prop_3_13_62.2 filter_3_13_62 (by decide +kernel)

theorem part_3_13_63_100 : Block [lp3, lp13, lp63] 0x80041008050 :=
  chunk _ [
    patch 4 6 481488 1455216 ban_1_3_13_317,
    patch 15 24 641928 641928 ban_1_3_13_317,
    patch 30 30 641928 641928 ban_3_8_13_317,
    patch 43 43 646408 928648 ban_3_8_12_195] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_13_63 : Ban [lp3, lp13, lp63] :=
  close prop_3_13_63.2 (filter_3_13_63.join part_3_13_63_100) (by decide +kernel)

theorem ban_3_13_65 : Ban [lp3, lp13, lp65] :=
  close prop_3_13_65.2 filter_3_13_65 (by decide +kernel)

theorem ban_3_13_67 : Ban [lp3, lp13, lp67] :=
  close prop_3_13_67.2 filter_3_13_67 (by decide +kernel)

theorem ban_3_13_70 : Ban [lp3, lp13, lp70] :=
  close prop_3_13_70.2 filter_3_13_70 (by decide +kernel)

theorem ban_3_13_73 : Ban [lp3, lp13, lp73] :=
  close prop_3_13_73.2 filter_3_13_73 (by decide +kernel)

theorem ban_3_13_78 : Ban [lp3, lp13, lp78] :=
  close prop_3_13_78.2 filter_3_13_78 (by decide +kernel)

theorem ban_3_13_83 : Ban [lp3, lp13, lp83] :=
  close prop_3_13_83.2 filter_3_13_83 (by decide +kernel)

theorem ban_3_13_84 : Ban [lp3, lp13, lp84] :=
  close prop_3_13_84.2 filter_3_13_84 (by decide +kernel)

theorem ban_3_13_92 : Ban [lp3, lp13, lp92] :=
  close prop_3_13_92.2 filter_3_13_92 (by decide +kernel)

theorem ban_3_13_93 : Ban [lp3, lp13, lp93] :=
  close prop_3_13_93.2 filter_3_13_93 (by decide +kernel)

theorem ban_3_13_98 : Ban [lp3, lp13, lp98] :=
  close prop_3_13_98.2 filter_3_13_98 (by decide +kernel)

end A7
