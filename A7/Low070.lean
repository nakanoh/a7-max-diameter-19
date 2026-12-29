module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData017
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_61_378 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls3, ls61, ls378]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_381 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 3 6 2 5 4]) 16 :=
  lowBound (l := [ls3, ls61, ls381]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls381_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_382 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 3 6 4 2 5]) 16 :=
  lowBound (l := [ls3, ls61, ls382]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls382_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_383 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 3 6 5 4 2]) 16 :=
  lowBound (l := [ls3, ls61, ls383]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls383_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_389 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 4 3 6 2 5]) 16 :=
  lowBound (l := [ls3, ls61, ls389]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls389_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_395 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 4 6 5 2 3]) 16 :=
  lowBound (l := [ls3, ls61, ls395]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls395_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_421_1186 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 2 0 3 5 6 4, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls3, ls61, ls421, ls1186]) (d := 8)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls421_ok (lowCons ls1186_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_421_1295 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 2 0 3 5 6 4, perm7 3 4 2 6 5 1 0]) 16 :=
  lowBound (l := [ls3, ls61, ls421, ls1295]) (d := 8)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls421_ok (lowCons ls1295_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_421_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 2 0 3 5 6 4, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls61, ls421, ls1554]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls421_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_421_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 2 0 3 5 6 4, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls61, ls421, ls2132]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls421_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_432 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls61, ls432]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_435 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 2 3 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls61, ls435]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls435_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_444 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 2 4 0 3 5 6]) 16 :=
  lowBound (l := [ls3, ls61, ls444]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls444_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_447 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls3, ls61, ls447]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_480 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 0 2 4 6 5]) 16 :=
  lowBound (l := [ls3, ls61, ls480]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls480_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_483 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 0 4 2 5 6]) 16 :=
  lowBound (l := [ls3, ls61, ls483]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls483_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_493 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 2 0 5 6 4]) 16 :=
  lowBound (l := [ls3, ls61, ls493]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls493_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_494 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 2 0 6 4 5]) 16 :=
  lowBound (l := [ls3, ls61, ls494]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls494_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_496 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 2 4 5 0 6]) 16 :=
  lowBound (l := [ls3, ls61, ls496]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls496_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_498 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 3 2 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls61, ls498]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls498_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
