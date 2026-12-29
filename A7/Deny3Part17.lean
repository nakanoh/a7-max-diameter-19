module

public import A7.Deny4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_3_157_594 : Ban [lp3, lp157, lp594] :=
  close prop_3_157_594.2 filter_3_157_594 (by decide +kernel)

theorem ban_3_157_688 : Ban [lp3, lp157, lp688] :=
  close prop_3_157_688.2 filter_3_157_688 (by decide +kernel)

theorem part_3_157_1189_100 : Block [lp3, lp157, lp1189] 0x10010000000000 :=
  chunk _ [
    patch 40 52 1750280 1747144 ban_1_12_61_782] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_157_1189 : Ban [lp3, lp157, lp1189] :=
  close prop_3_157_1189.2 (filter_3_157_1189.join part_3_157_1189_100) (by decide +kernel)

theorem ban_3_157_1296 : Ban [lp3, lp157, lp1296] :=
  close prop_3_157_1296.2 filter_3_157_1296 (by decide +kernel)

theorem ban_3_158_161 : Ban [lp3, lp158, lp161] :=
  close prop_3_158_161.2 filter_3_158_161 (by decide +kernel)

theorem ban_3_158_221 : Ban [lp3, lp158, lp221] :=
  close prop_3_158_221.2 filter_3_158_221 (by decide +kernel)

theorem ban_3_158_269 : Ban [lp3, lp158, lp269] :=
  close prop_3_158_269.2 filter_3_158_269 (by decide +kernel)

theorem ban_3_158_286 : Ban [lp3, lp158, lp286] :=
  close prop_3_158_286.2 filter_3_158_286 (by decide +kernel)

theorem ban_3_160_172 : Ban [lp3, lp160, lp172] :=
  close prop_3_160_172.2 filter_3_160_172 (by decide +kernel)

theorem ban_3_161_173 : Ban [lp3, lp161, lp173] :=
  close prop_3_161_173.2 filter_3_161_173 (by decide +kernel)

theorem ban_3_161_1541 : Ban [lp3, lp161, lp1541] :=
  close prop_3_161_1541.2 filter_3_161_1541 (by decide +kernel)

theorem part_3_162_174_100 : Block [lp3, lp162, lp174] 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  chunk _ [
    patch 363 363 584227 1151402 ban_3_60_421_422,
    patch 780 780 1745667 1745177 ban_3_60_421_422,
    patch 1284 1284 579635 405930 ban_3_61_421_422,
    patch 1647 1647 576051 377258 ban_3_61_421_422,
    patch 1916 1916 1450883 741657 ban_3_61_421_422,
    patch 2276 2276 1221507 712985 ban_3_61_421_422] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_162_174 : Ban [lp3, lp162, lp174] :=
  close prop_3_162_174.2 (filter_3_162_174.join part_3_162_174_100) (by decide +kernel)

theorem ban_3_162_178 : Ban [lp3, lp162, lp178] :=
  close prop_3_162_178.2 filter_3_162_178 (by decide +kernel)

theorem part_3_162_271_100 : Block [lp3, lp162, lp271] 0x8000010000000001080000000000000040100000000002000100000000000000000000000000000000000000 :=
  chunk _ [
    patch 152 288 1754760 1754760 ban_3_152_162_271,
    patch 169 169 1644384 1644384 ban_3_152_162_169,
    patch 212 351 1521800 1521800 ban_3_152_162_271,
    patch 222 222 734048 1382808 ban_3_152_162_169,
    patch 283 283 386400 1121008 ban_3_152_162_169,
    patch 328 328 830816 859432 ban_3_152_162_169] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_162_271 : Ban [lp3, lp162, lp271] :=
  close prop_3_162_271.2 (filter_3_162_271.join part_3_162_271_100) (by decide +kernel)

theorem ban_3_162_400 : Ban [lp3, lp162, lp400] :=
  close prop_3_162_400.2 filter_3_162_400 (by decide +kernel)

theorem ban_3_162_403 : Ban [lp3, lp162, lp403] :=
  close prop_3_162_403.2 filter_3_162_403 (by decide +kernel)

theorem ban_3_162_421 : Ban [lp3, lp162, lp421] :=
  close prop_3_162_421.2 filter_3_162_421 (by decide +kernel)

theorem ban_3_162_517 : Ban [lp3, lp162, lp517] :=
  close prop_3_162_517.2 filter_3_162_517 (by decide +kernel)

theorem ban_3_162_522 : Ban [lp3, lp162, lp522] :=
  close prop_3_162_522.2 filter_3_162_522 (by decide +kernel)

theorem ban_3_162_640 : Ban [lp3, lp162, lp640] :=
  close prop_3_162_640.2 filter_3_162_640 (by decide +kernel)

theorem ban_3_162_1182 : Ban [lp3, lp162, lp1182] :=
  close prop_3_162_1182.2 filter_3_162_1182 (by decide +kernel)

theorem part_3_162_1194_100 : Block [lp3, lp162, lp1194] 0x90090000000000 :=
  chunk _ [
    patch 40 52 1750280 1747144 ban_1_12_73_794,
    patch 43 43 1174152 1174152 ban_3_12_271_1900,
    patch 55 55 941192 941192 ban_3_12_271_1900] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_162_1194 : Ban [lp3, lp162, lp1194] :=
  close prop_3_162_1194.2 (filter_3_162_1194.join part_3_162_1194_100) (by decide +kernel)

theorem ban_3_162_1198 : Ban [lp3, lp162, lp1198] :=
  close prop_3_162_1198.2 filter_3_162_1198 (by decide +kernel)

theorem ban_3_162_1296 : Ban [lp3, lp162, lp1296] :=
  close prop_3_162_1296.2 filter_3_162_1296 (by decide +kernel)

end A7
