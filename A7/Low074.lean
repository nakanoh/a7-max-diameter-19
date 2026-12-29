module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData006
public import A7.LData008
public import A7.LData011
public import A7.LData014
public import A7.LData016
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_61_1535_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 3 6 5 0 2, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1535, ls1554]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1535_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_1540 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 5 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1540]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1540_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1545 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 5 6 0 3 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1545]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1545_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1546 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 5 6 2 0 3]) 16 :=
  lowBound (l := [ls3, ls61, ls1546]) (d := 12)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1546_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1587 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 2 3 1 0 6 5]) 16 :=
  lowBound (l := [ls3, ls61, ls1587]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1587_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1590 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 2 3 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1590]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1590_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1594 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 2 3 6 1 0 5]) 16 :=
  lowBound (l := [ls3, ls61, ls1594]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1594_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1601 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 2 5 1 6 0 3]) 16 :=
  lowBound (l := [ls3, ls61, ls1601]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1601_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1602 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 2 5 3 0 6 1]) 16 :=
  lowBound (l := [ls3, ls61, ls1602]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1602_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1737 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 5 6 3 0 2 1]) 16 :=
  lowBound (l := [ls3, ls61, ls1737]) (d := 12)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1737_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls73, ls372]) (d := 12)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_373 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 3 2 5 6 4]) 16 :=
  lowBound (l := [ls3, ls73, ls373]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls373_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_377 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 3 4 6 5 2]) 16 :=
  lowBound (l := [ls3, ls73, ls377]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls377_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_378 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls3, ls73, ls378]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_382 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 3 6 4 2 5]) 16 :=
  lowBound (l := [ls3, ls73, ls382]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls382_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls73, ls387]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_391 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls3, ls73, ls391]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_394 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 4 6 3 5 2]) 16 :=
  lowBound (l := [ls3, ls73, ls394]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls394_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls73, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_407 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 5 6 4 3 2]) 16 :=
  lowBound (l := [ls3, ls73, ls407]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls407_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
