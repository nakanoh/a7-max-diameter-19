module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData013
public import A7.LData016
public import A7.LData020
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_75_1532 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls1, ls75, ls1532]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_1547 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 4 1 5 6 3 2 0]) 16 :=
  lowBound (l := [ls1, ls75, ls1547]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls1547_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_1587 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 4 2 3 1 0 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls1587]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls1587_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_1650 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 4 3 2 5 0 6 1]) 16 :=
  lowBound (l := [ls1, ls75, ls1650]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls1650_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_1891 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 5 1 3 4 2 6 0]) 16 :=
  lowBound (l := [ls1, ls75, ls1891]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls1891_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_1939 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 5 2 1 4 3 6 0]) 16 :=
  lowBound (l := [ls1, ls75, ls1939]) (d := 9)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls1939_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_1948 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 5 2 3 1 4 6 0]) 16 :=
  lowBound (l := [ls1, ls75, ls1948]) (d := 9)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls1948_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_2011 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 5 3 2 4 1 6 0]) 16 :=
  lowBound (l := [ls1, ls75, ls2011]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls2011_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_2020 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 5 3 4 1 2 6 0]) 16 :=
  lowBound (l := [ls1, ls75, ls2020]) (d := 9)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls2020_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls76, ls372]) (d := 9)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_376 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls1, ls76, ls376]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_378 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls378]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_391 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls1, ls76, ls391]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls76, ls424]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_426 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 2 0 5 3 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls426]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls426_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls433]) (d := 9)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_448 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 2 4 3 5 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls448]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls448_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_459 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 2 5 3 0 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls459]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls459_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_481 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 3 0 2 5 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls481]) (d := 9)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls481_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_496 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 3 2 4 5 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls496]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls496_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
