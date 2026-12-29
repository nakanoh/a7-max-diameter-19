module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData011
public import A7.LData015
public import A7.LData018

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_80_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls80, ls372]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_380 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 0 3 5 6 2 4]) 16 :=
  lowBound (l := [ls3, ls80, ls380]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls380_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls80, ls387]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_389 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 0 4 3 6 2 5]) 16 :=
  lowBound (l := [ls3, ls80, ls389]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls389_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls80, ls400]) (d := 12)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_401 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 0 5 3 6 4 2]) 16 :=
  lowBound (l := [ls3, ls80, ls401]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls401_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_412 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls3, ls80, ls412]) (d := 11)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls412_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_424 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls3, ls80, ls424]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_428 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls3, ls80, ls428]) (d := 11)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls428_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_475 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 2 6 4 3 5 0]) 16 :=
  lowBound (l := [ls3, ls80, ls475]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls475_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_500 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 3 2 5 6 0 4]) 16 :=
  lowBound (l := [ls3, ls80, ls500]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls500_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls80, ls505]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_506 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls3, ls80, ls506]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls80, ls516]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls80, ls517]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_528 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls3, ls80, ls528]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_529 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls3, ls80, ls529]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls80, ls568]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_591 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 4 6 2 0 5 3]) 16 :=
  lowBound (l := [ls3, ls80, ls591]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls591_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_599 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 4 6 5 3 2 0]) 16 :=
  lowBound (l := [ls3, ls80, ls599]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls599_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
