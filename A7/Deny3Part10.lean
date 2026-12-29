module

public import A7.Deny4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_3_13_106 : Ban [lp3, lp13, lp106] :=
  close prop_3_13_106.2 filter_3_13_106 (by decide +kernel)

theorem ban_3_13_110 : Ban [lp3, lp13, lp110] :=
  close prop_3_13_110.2 filter_3_13_110 (by decide +kernel)

theorem ban_3_13_115 : Ban [lp3, lp13, lp115] :=
  close prop_3_13_115.2 filter_3_13_115 (by decide +kernel)

theorem ban_3_13_116 : Ban [lp3, lp13, lp116] :=
  close prop_3_13_116.2 filter_3_13_116 (by decide +kernel)

theorem ban_3_13_117 : Ban [lp3, lp13, lp117] :=
  close prop_3_13_117.2 filter_3_13_117 (by decide +kernel)

theorem part_3_13_134_100 : Block [lp3, lp13, lp134] 0x6 :=
  chunk _ [
    patch 1 2 1754760 1754760 ban_1_3_13_134] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_13_134 : Ban [lp3, lp13, lp134] :=
  close prop_3_13_134.2 (filter_3_13_134.join part_3_13_134_100) (by decide +kernel)

theorem ban_3_13_143 : Ban [lp3, lp13, lp143] :=
  close prop_3_13_143.2 filter_3_13_143 (by decide +kernel)

theorem part_3_13_152_100 : Block [lp3, lp13, lp152] 0x800040000100 :=
  chunk _ [
    patch 8 8 1754760 1754760 ban_3_8_13_152,
    patch 30 30 641928 641928 ban_3_8_13_152,
    patch 47 47 1754760 1754760 ban_3_13_47_152] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_13_152 : Ban [lp3, lp13, lp152] :=
  close prop_3_13_152.2 (filter_3_13_152.join part_3_13_152_100) (by decide +kernel)

theorem part_3_13_157_100 : Block [lp3, lp13, lp157] 0x80000000000 :=
  chunk _ [
    patch 43 43 646408 928648 ban_3_8_12_319] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_13_157 : Ban [lp3, lp13, lp157] :=
  close prop_3_13_157.2 (filter_3_13_157.join part_3_13_157_100) (by decide +kernel)

theorem part_3_13_162_100 : Block [lp3, lp13, lp162] 0x80080000000100 :=
  chunk _ [
    patch 8 8 1726088 1726088 ban_3_8_13_152,
    patch 43 43 646408 928648 ban_3_8_12_271,
    patch 55 55 944776 1170568 ban_3_12_41_280] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_13_162 : Ban [lp3, lp13, lp162] :=
  close prop_3_13_162.2 (filter_3_13_162.join part_3_13_162_100) (by decide +kernel)

theorem ban_3_13_165 : Ban [lp3, lp13, lp165] :=
  close prop_3_13_165.2 filter_3_13_165 (by decide +kernel)

theorem ban_3_13_169 : Ban [lp3, lp13, lp169] :=
  close prop_3_13_169.2 filter_3_13_169 (by decide +kernel)

theorem ban_3_13_174 : Ban [lp3, lp13, lp174] :=
  close prop_3_13_174.2 filter_3_13_174 (by decide +kernel)

theorem ban_3_13_178 : Ban [lp3, lp13, lp178] :=
  close prop_3_13_178.2 filter_3_13_178 (by decide +kernel)

theorem part_3_13_198_100 : Block [lp3, lp13, lp198] 0x50 :=
  chunk _ [
    patch 4 6 944776 1170568 ban_1_3_41_317] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_13_198 : Ban [lp3, lp13, lp198] :=
  close prop_3_13_198.2 (filter_3_13_198.join part_3_13_198_100) (by decide +kernel)

theorem ban_3_13_201 : Ban [lp3, lp13, lp201] :=
  close prop_3_13_201.2 filter_3_13_201 (by decide +kernel)

theorem ban_3_13_225 : Ban [lp3, lp13, lp225] :=
  close prop_3_13_225.2 filter_3_13_225 (by decide +kernel)

theorem part_3_13_234_100 : Block [lp3, lp13, lp234] 0x80000000800 :=
  chunk _ [
    patch 11 11 1267336 1468040 ban_3_8_12_283,
    patch 43 43 646408 928648 ban_3_8_12_283] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_13_234 : Ban [lp3, lp13, lp234] :=
  close prop_3_13_234.2 (filter_3_13_234.join part_3_13_234_100) (by decide +kernel)

theorem ban_3_13_360 : Ban [lp3, lp13, lp360] :=
  close prop_3_13_360.2 filter_3_13_360 (by decide +kernel)

theorem ban_3_13_361 : Ban [lp3, lp13, lp361] :=
  close prop_3_13_361.2 filter_3_13_361 (by decide +kernel)

theorem ban_3_13_362 : Ban [lp3, lp13, lp362] :=
  close prop_3_13_362.2 filter_3_13_362 (by decide +kernel)

theorem ban_3_13_364 : Ban [lp3, lp13, lp364] :=
  close prop_3_13_364.2 filter_3_13_364 (by decide +kernel)

theorem ban_3_13_367 : Ban [lp3, lp13, lp367] :=
  close prop_3_13_367.2 filter_3_13_367 (by decide +kernel)

theorem ban_3_13_370 : Ban [lp3, lp13, lp370] :=
  close prop_3_13_370.2 filter_3_13_370 (by decide +kernel)

end A7
