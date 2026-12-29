module

public import A7.Deny4
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_3_162_1299 : Ban [lp3, lp162, lp1299] :=
  close prop_3_162_1299.2 filter_3_162_1299 (by decide +kernel)

theorem ban_3_166_178 : Ban [lp3, lp166, lp178] :=
  close prop_3_166_178.2 filter_3_166_178 (by decide +kernel)

theorem ban_3_166_422 : Ban [lp3, lp166, lp422] :=
  close prop_3_166_422.2 filter_3_166_422 (by decide +kernel)

theorem ban_3_166_582 : Ban [lp3, lp166, lp582] :=
  close prop_3_166_582.2 filter_3_166_582 (by decide +kernel)

theorem ban_3_372_643 : Ban [lp3, lp372, lp643] :=
  close prop_3_372_643.2 filter_3_372_643 (by decide +kernel)

theorem ban_3_375_628 : Ban [lp3, lp375, lp628] :=
  close prop_3_375_628.2 filter_3_375_628 (by decide +kernel)

theorem ban_3_375_631 : Ban [lp3, lp375, lp631] :=
  close prop_3_375_631.2 filter_3_375_631 (by decide +kernel)

theorem ban_3_376_388 : Ban [lp3, lp376, lp388] :=
  close prop_3_376_388.2 filter_3_376_388 (by decide +kernel)

theorem ban_3_376_391 : Ban [lp3, lp376, lp391] :=
  close prop_3_376_391.2 filter_3_376_391 (by decide +kernel)

theorem part_3_421_422_100 : Block [lp3, lp421, lp422] 0x7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000 :=
  chunk _ [
    patch 60 60 1754760 1754760 ban_3_60_421_422,
    patch 61 61 1754760 1754760 ban_3_61_421_422,
    patch 62 62 1525384 1525384 ban_3_61_421_422,
    patch 360 360 1754641 1754690 ban_3_60_421_422,
    patch 361 361 1754641 1754690 ban_3_61_421_422,
    patch 362 362 1525265 1525314 ban_3_61_421_422,
    patch 780 780 1754753 1754753 ban_3_60_421_422,
    patch 781 781 1754753 1754753 ban_3_61_421_422,
    patch 782 782 1525377 1525377 ban_3_61_421_422] _ (by decide +kernel) (by decide +kernel)

theorem ban_3_421_422 : Ban [lp3, lp421, lp422] :=
  close prop_3_421_422.2 (filter_3_421_422.join part_3_421_422_100) (by decide +kernel)

theorem ban_3_421_582 : Ban [lp3, lp421, lp582] :=
  close prop_3_421_582.2 filter_3_421_582 (by decide +kernel)

theorem ban_3_421_640 : Ban [lp3, lp421, lp640] :=
  close prop_3_421_640.2 filter_3_421_640 (by decide +kernel)

theorem ban_3_421_643 : Ban [lp3, lp421, lp643] :=
  close prop_3_421_643.2 filter_3_421_643 (by decide +kernel)

theorem ban_3_517_529 : Ban [lp3, lp517, lp529] :=
  close prop_3_517_529.2 filter_3_517_529 (by decide +kernel)

theorem ban_3_517_534 : Ban [lp3, lp517, lp534] :=
  close prop_3_517_534.2 filter_3_517_534 (by decide +kernel)

theorem ban_3_517_582 : Ban [lp3, lp517, lp582] :=
  close prop_3_517_582.2 filter_3_517_582 (by decide +kernel)

theorem ban_3_517_628 : Ban [lp3, lp517, lp628] :=
  close prop_3_517_628.2 filter_3_517_628 (by decide +kernel)

theorem ban_3_517_1296 : Ban [lp3, lp517, lp1296] :=
  close prop_3_517_1296.2 filter_3_517_1296 (by decide +kernel)

theorem ban_3_517_1299 : Ban [lp3, lp517, lp1299] :=
  close prop_3_517_1299.2 filter_3_517_1299 (by decide +kernel)

theorem ban_3_522_534 : Ban [lp3, lp522, lp534] :=
  close prop_3_522_534.2 filter_3_522_534 (by decide +kernel)

theorem ban_3_522_577 : Ban [lp3, lp522, lp577] :=
  close prop_3_522_577.2 filter_3_522_577 (by decide +kernel)

theorem ban_3_522_1296 : Ban [lp3, lp522, lp1296] :=
  close prop_3_522_1296.2 filter_3_522_1296 (by decide +kernel)

theorem ban_3_522_1299 : Ban [lp3, lp522, lp1299] :=
  close prop_3_522_1299.2 filter_3_522_1299 (by decide +kernel)

theorem ban_3_522_1311 : Ban [lp3, lp522, lp1311] :=
  close prop_3_522_1311.2 filter_3_522_1311 (by decide +kernel)

end A7
