module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData009
public import A7.LData013
public import A7.LData015
public import A7.LData019
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_12_1713 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 4 5 2 6 0 3 1]) 16 :=
  lowBound (l := [ls1, ls12, ls1713]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls1713_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_1715 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 4 5 2 6 3 1 0]) 16 :=
  lowBound (l := [ls1, ls12, ls1715]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls1715_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_2135 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 5 6 2 4 3 1 0]) 16 :=
  lowBound (l := [ls1, ls12, ls2135]) (d := 13)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls2135_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_67_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 0 2 1 5 4 3 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls15, ls67, ls367]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls67_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_15_67_787 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 0 2 1 5 4 3 6, perm7 2 1 0 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls15, ls67, ls787]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls67_ok (lowCons ls787_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_15_67_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 0 2 1 5 4 3 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls15, ls67, ls1518]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls67_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_15_67_2243 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 0 2 1 5 4 3 6, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls1, ls15, ls67, ls2243]) (d := 10)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls67_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_15_198_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 0 4 2 5 1 3 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls15, ls198, ls367]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls198_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_15_198_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 0 4 2 5 1 3 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls15, ls198, ls1518]) (d := 7)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls198_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_15_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls15, ls420]) (d := 11)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls420_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_423 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls1, ls15, ls423]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls423_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls15, ls424]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_432 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls15, ls432]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls15, ls433]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_447 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls15, ls447]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_448 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 2 4 3 5 0 6]) 16 :=
  lowBound (l := [ls1, ls15, ls448]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls448_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_459 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 2 5 3 0 4 6]) 16 :=
  lowBound (l := [ls1, ls15, ls459]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls459_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls15, ls555]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls555_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_567 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls1, ls15, ls567]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls15, ls840]) (d := 11)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls840_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
