module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData012
public import A7.LData014
public import A7.LData018
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_80_1279 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 4 1 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1279]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1279_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1291 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 4 2 5 1 6 0]) 16 :=
  lowBound (l := [ls3, ls80, ls1291]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1291_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1342 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 5 1 6 2 0 4]) 16 :=
  lowBound (l := [ls3, ls80, ls1342]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1342_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1345]) (d := 12)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1345_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1350 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 5 2 4 0 6 1]) 16 :=
  lowBound (l := [ls3, ls80, ls1350]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1350_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1354 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 5 2 6 1 4 0]) 16 :=
  lowBound (l := [ls3, ls80, ls1354]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1354_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1413 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 6 2 5 0 4 1]) 16 :=
  lowBound (l := [ls3, ls80, ls1413]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1413_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1422 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 6 4 2 0 5 1]) 16 :=
  lowBound (l := [ls3, ls80, ls1422]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1422_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1532 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls3, ls80, ls1532]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1541 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 1 5 2 6 3 0]) 16 :=
  lowBound (l := [ls3, ls80, ls1541]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1541_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1542 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1542]) (d := 12)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1542_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1575 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1575]) (d := 12)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1575_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1580 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 2 1 5 6 3 0]) 16 :=
  lowBound (l := [ls3, ls80, ls1580]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1580_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1589 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls3, ls80, ls1589]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1590 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 2 3 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1590]) (d := 10)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1590_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1599 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 2 5 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1599]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1599_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1637 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 3 1 2 6 5 0]) 16 :=
  lowBound (l := [ls3, ls80, ls1637]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1637_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1710 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1710]) (d := 12)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1710_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls145, ls387]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_388 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 0 4 3 5 6 2]) 16 :=
  lowBound (l := [ls3, ls145, ls388]) (d := 11)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls388_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
