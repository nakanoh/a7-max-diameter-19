module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData013
public import A7.LData015
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_13_178_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 5 2 1 4, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls13, ls178, ls367]) (d := 8)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls178_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_178_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 5 2 1 4, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls178, ls1554]) (d := 8)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls178_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_234_361 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 4 6 3 1 5 2, perm7 1 0 2 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls13, ls234, ls361]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls234_ok (lowCons ls361_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_234_370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 4 6 3 1 5 2, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls3, ls13, ls234, ls370]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls234_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_421 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls3, ls13, ls421]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_424 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls3, ls13, ls424]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_425 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls3, ls13, ls425]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls425_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_427 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls3, ls13, ls427]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_431 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 0 6 5 4 3]) 16 :=
  lowBound (l := [ls3, ls13, ls431]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls431_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_432 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls13, ls432]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_435 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 3 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls435]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls435_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_444 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 4 0 3 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls444]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls444_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_447 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls3, ls13, ls447]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_463 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 2 5 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls13, ls463]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls463_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_493 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 2 0 5 6 4]) 16 :=
  lowBound (l := [ls3, ls13, ls493]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls493_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_495 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 2 4 0 6 5]) 16 :=
  lowBound (l := [ls3, ls13, ls495]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls495_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_496 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 2 4 5 0 6]) 16 :=
  lowBound (l := [ls3, ls13, ls496]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls496_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_498 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 2 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls13, ls498]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls498_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_500 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 2 5 6 0 4]) 16 :=
  lowBound (l := [ls3, ls13, ls500]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls500_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls13, ls505]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
