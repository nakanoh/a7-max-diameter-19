module

public import A7.Deny4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_3_147_165 : Ban [lp3, lp147, lp165] :=
  close prop_3_147_165.2 filter_3_147_165 (by decide +kernel)

theorem ban_3_147_372 : Ban [lp3, lp147, lp372] :=
  close prop_3_147_372.2 filter_3_147_372 (by decide +kernel)

theorem ban_3_147_1939 : Ban [lp3, lp147, lp1939] :=
  close prop_3_147_1939.2 filter_3_147_1939 (by decide +kernel)

theorem part_3_152_162_100 : Block [lp3, lp152, lp162] 0x10000000000000000080000000000040000000000002000000000000000000000000000000000000000100 :=
  chunk _ [
    patch 8 8 1754760 1754760 ban_3_8_152_162,
    patch 169 169 1754760 1754760 ban_3_152_162_169,
    patch 222 222 1754760 1754760 ban_3_152_162_222,
    patch 271 340 1754760 1754760 ban_3_152_162_271] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_152_162 : Ban [lp3, lp152, lp162] :=
  close prop_3_152_162.2 (filter_3_152_162.join part_3_152_162_100) (by decide +kernel)

theorem ban_3_152_166 : Ban [lp3, lp152, lp166] :=
  close prop_3_152_166.2 filter_3_152_166 (by decide +kernel)

theorem part_3_152_169_100 : Block [lp3, lp152, lp169] 0x10000000000080000000000002000000000000000040000000000000000000000000000000000000100 :=
  chunk _ [
    patch 8 8 1754760 1754760 ban_3_8_152_169,
    patch 162 229 1754760 1754760 ban_3_152_162_169,
    patch 283 283 1754760 1754760 ban_3_152_169_283,
    patch 328 328 1092504 647976 ban_3_8_152_222] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_152_169 : Ban [lp3, lp152, lp169] :=
  close prop_3_152_169.2 (filter_3_152_169.join part_3_152_169_100) (by decide +kernel)

theorem ban_3_152_178 : Ban [lp3, lp152, lp178] :=
  close prop_3_152_178.2 filter_3_152_178 (by decide +kernel)

theorem ban_3_152_221 : Ban [lp3, lp152, lp221] :=
  close prop_3_152_221.2 filter_3_152_221 (by decide +kernel)

theorem part_3_152_222_100 : Block [lp3, lp152, lp222] 0x10000000000080000000000002000000000000000040000000000000000000000000000000000000100 :=
  chunk _ [
    patch 8 8 1754760 1754760 ban_3_8_152_222,
    patch 162 229 1754760 1754760 ban_3_152_162_222,
    patch 283 283 705432 705432 ban_3_8_152_222,
    patch 328 328 1754760 1754760 ban_3_152_222_328] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_152_222 : Ban [lp3, lp152, lp222] :=
  close prop_3_152_222.2 (filter_3_152_222.join part_3_152_222_100) (by decide +kernel)

theorem ban_3_152_422 : Ban [lp3, lp152, lp422] :=
  close prop_3_152_422.2 filter_3_152_422 (by decide +kernel)

theorem ban_3_152_1186 : Ban [lp3, lp152, lp1186] :=
  close prop_3_152_1186.2 filter_3_152_1186 (by decide +kernel)

theorem ban_3_152_1189 : Ban [lp3, lp152, lp1189] :=
  close prop_3_152_1189.2 filter_3_152_1189 (by decide +kernel)

theorem ban_3_152_1194 : Ban [lp3, lp152, lp1194] :=
  close prop_3_152_1194.2 filter_3_152_1194 (by decide +kernel)

theorem ban_3_152_1198 : Ban [lp3, lp152, lp1198] :=
  close prop_3_152_1198.2 filter_3_152_1198 (by decide +kernel)

theorem ban_3_152_1338 : Ban [lp3, lp152, lp1338] :=
  close prop_3_152_1338.2 filter_3_152_1338 (by decide +kernel)

theorem ban_3_152_1345 : Ban [lp3, lp152, lp1345] :=
  close prop_3_152_1345.2 filter_3_152_1345 (by decide +kernel)

theorem ban_3_152_1349 : Ban [lp3, lp152, lp1349] :=
  close prop_3_152_1349.2 filter_3_152_1349 (by decide +kernel)

theorem part_3_157_174_100 : Block [lp3, lp157, lp174] 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008001080080000000008010010000000000000800000000000000800000000000000000000000000000000000800 :=
  chunk _ [
    patch 11 11 1267336 1468040 ban_3_8_152_169,
    patch 155 348 1525384 1525384 ban_3_152_162_169,
    patch 215 291 1751176 1751176 ban_3_152_162_222,
    patch 268 268 372064 858928 ban_3_8_152_169,
    patch 280 331 726880 1382304 ban_3_152_162_169,
    patch 343 343 1135512 680792 ban_3_152_169_283,
    patch 363 363 584227 1151402 ban_3_60_361_422,
    patch 780 780 1745667 1745177 ban_3_60_361_422,
    patch 1284 1284 59563 1093806 ban_3_61_362_422,
    patch 1647 1647 51891 377006 ban_3_60_361_422,
    patch 1916 1916 1450883 741657 ban_3_61_362_422,
    patch 2276 2276 1213331 712796 ban_3_60_361_422] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_157_174 : Ban [lp3, lp157, lp174] :=
  close prop_3_157_174.2 (filter_3_157_174.join part_3_157_174_100) (by decide +kernel)

theorem part_3_157_343_100 : Block [lp3, lp157, lp343] 0x1000080000000008010000000000000002800000000040000800000000000000000000000000000000000000 :=
  chunk _ [
    patch 155 348 1525384 1525384 ban_3_152_169_283,
    patch 174 217 1135512 680792 ban_3_152_169_283,
    patch 215 291 1751176 1751176 ban_3_152_222_328,
    patch 280 331 436632 701232 ban_3_152_169_283] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_157_343 : Ban [lp3, lp157, lp343] :=
  close prop_3_157_343.2 (filter_3_157_343.join part_3_157_343_100) (by decide +kernel)

theorem ban_3_157_403 : Ban [lp3, lp157, lp403] :=
  close prop_3_157_403.2 filter_3_157_403 (by decide +kernel)

theorem ban_3_157_412 : Ban [lp3, lp157, lp412] :=
  close prop_3_157_412.2 filter_3_157_412 (by decide +kernel)

theorem ban_3_157_424 : Ban [lp3, lp157, lp424] :=
  close prop_3_157_424.2 filter_3_157_424 (by decide +kernel)

theorem ban_3_157_517 : Ban [lp3, lp157, lp517] :=
  close prop_3_157_517.2 filter_3_157_517 (by decide +kernel)

theorem ban_3_157_589 : Ban [lp3, lp157, lp589] :=
  close prop_3_157_589.2 filter_3_157_589 (by decide +kernel)

end A7
