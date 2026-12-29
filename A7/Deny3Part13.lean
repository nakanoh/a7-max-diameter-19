module

public import A7.Deny4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_3_61_169 : Ban [lp3, lp61, lp169] :=
  close prop_3_61_169.2 filter_3_61_169 (by decide +kernel)

theorem ban_3_61_174 : Ban [lp3, lp61, lp174] :=
  close prop_3_61_174.2 filter_3_61_174 (by decide +kernel)

theorem part_3_61_362_100 : Block [lp3, lp61, lp362] 0x6000000000000003000000000000000000000000000000000000000000000000000000000000000000000000005000000000000003000000000000000000000000000000000000000000000000000000000000000000000000005000000000000006 :=
  chunk _ [
    patch 1 2 1754760 1754760 ban_1_3_61_362,
    patch 60 60 1156008 584472 ban_3_12_63_1903,
    patch 62 62 1127336 584024 ban_3_12_144_1879,
    patch 360 360 926254 56602 ban_3_12_63_1903,
    patch 361 361 668206 55706 ban_3_12_144_1879,
    patch 420 720 369068 559923 ban_1_12_61_840,
    patch 422 721 1754760 1754760 ban_3_61_362_422,
    patch 781 781 479458 1446963 ban_3_12_283_2132,
    patch 782 782 1626275 1708203 ban_3_12_283_2132] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_61_362 : Ban [lp3, lp61, lp362] :=
  close prop_3_61_362.2 (filter_3_61_362.join part_3_61_362_100) (by decide +kernel)

theorem ban_3_61_370 : Ban [lp3, lp61, lp370] :=
  close prop_3_61_370.2 filter_3_61_370 (by decide +kernel)

theorem part_3_61_421_100 : Block [lp3, lp61, lp421] 0x6000000000000003000000000000000000000000000000000000000000000000000000000000000000000000005000000000000003000000000000000000000000000000000000000000000000000000000000000000000000005000000000000006 :=
  chunk _ [
    patch 1 2 1754760 1754760 ban_1_3_61_421,
    patch 60 60 1156008 584472 ban_3_12_63_1891,
    patch 62 62 668584 579992 ban_3_12_144_1891,
    patch 360 360 1754634 1754634 ban_3_60_361_422,
    patch 361 361 479514 1450547 ban_3_12_271_2132,
    patch 420 720 369068 559923 ban_1_12_73_840,
    patch 422 721 1754760 1754760 ban_3_61_421_422,
    patch 781 781 479444 1442931 ban_3_12_271_2132,
    patch 782 782 1754704 1754704 ban_3_61_362_422] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_61_421 : Ban [lp3, lp61, lp421] :=
  close prop_3_61_421.2 (filter_3_61_421.join part_3_61_421_100) (by decide +kernel)

theorem ban_3_61_431 : Ban [lp3, lp61, lp431] :=
  close prop_3_61_431.2 filter_3_61_431 (by decide +kernel)

theorem ban_3_61_522 : Ban [lp3, lp61, lp522] :=
  close prop_3_61_522.2 filter_3_61_522 (by decide +kernel)

theorem ban_3_61_594 : Ban [lp3, lp61, lp594] :=
  close prop_3_61_594.2 filter_3_61_594 (by decide +kernel)

theorem ban_3_61_1164 : Ban [lp3, lp61, lp1164] :=
  close prop_3_61_1164.2 filter_3_61_1164 (by decide +kernel)

theorem ban_3_61_1175 : Ban [lp3, lp61, lp1175] :=
  close prop_3_61_1175.2 filter_3_61_1175 (by decide +kernel)

theorem ban_3_61_1177 : Ban [lp3, lp61, lp1177] :=
  close prop_3_61_1177.2 filter_3_61_1177 (by decide +kernel)

theorem ban_3_61_1186 : Ban [lp3, lp61, lp1186] :=
  close prop_3_61_1186.2 filter_3_61_1186 (by decide +kernel)

theorem ban_3_61_1216 : Ban [lp3, lp61, lp1216] :=
  close prop_3_61_1216.2 filter_3_61_1216 (by decide +kernel)

theorem ban_3_61_1535 : Ban [lp3, lp61, lp1535] :=
  close prop_3_61_1535.2 filter_3_61_1535 (by decide +kernel)

theorem ban_3_61_1553 : Ban [lp3, lp61, lp1553] :=
  close prop_3_61_1553.2 filter_3_61_1553 (by decide +kernel)

theorem ban_3_61_1554 : Ban [lp3, lp61, lp1554] :=
  close prop_3_61_1554.2 filter_3_61_1554 (by decide +kernel)

theorem ban_3_61_1577 : Ban [lp3, lp61, lp1577] :=
  close prop_3_61_1577.2 filter_3_61_1577 (by decide +kernel)

theorem ban_3_64_75 : Ban [lp3, lp64, lp75] :=
  close prop_3_64_75.2 filter_3_64_75 (by decide +kernel)

theorem ban_3_64_83 : Ban [lp3, lp64, lp83] :=
  close prop_3_64_83.2 filter_3_64_83 (by decide +kernel)

theorem ban_3_64_152 : Ban [lp3, lp64, lp152] :=
  close prop_3_64_152.2 filter_3_64_152 (by decide +kernel)

theorem ban_3_64_169 : Ban [lp3, lp64, lp169] :=
  close prop_3_64_169.2 filter_3_64_169 (by decide +kernel)

theorem ban_3_64_178 : Ban [lp3, lp64, lp178] :=
  close prop_3_64_178.2 filter_3_64_178 (by decide +kernel)

theorem ban_3_64_364 : Ban [lp3, lp64, lp364] :=
  close prop_3_64_364.2 filter_3_64_364 (by decide +kernel)

theorem ban_3_64_428 : Ban [lp3, lp64, lp428] :=
  close prop_3_64_428.2 filter_3_64_428 (by decide +kernel)

end A7
