module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData011
public import A7.LData016
public import A7.LData017
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_73_1254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 6 4 0 5 1]) 16 :=
  lowBound (l := [ls3, ls73, ls1254]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1259 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 6 5 4 0 1]) 16 :=
  lowBound (l := [ls3, ls73, ls1259]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1259_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1299]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls3, ls73, ls1370]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1528 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 1 3 2 5 6 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1528]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1529 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 1 3 2 6 0 5]) 16 :=
  lowBound (l := [ls3, ls73, ls1529]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1532 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1532]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1533 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 1 3 6 0 2 5]) 16 :=
  lowBound (l := [ls3, ls73, ls1533]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1533_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1542 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1542]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1542_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1545 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 1 5 6 0 3 2]) 16 :=
  lowBound (l := [ls3, ls73, ls1545]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1545_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 1 6 2 5 0 3]) 16 :=
  lowBound (l := [ls3, ls73, ls1553]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1553_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls73, ls1554]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1554_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1575 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1575]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1575_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1576 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 1 3 5 6 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1576]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1576_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 1 5 3 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1579]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1587 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 3 1 0 6 5]) 16 :=
  lowBound (l := [ls3, ls73, ls1587]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1587_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1588 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 3 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1588]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1588_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1589 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1589]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1591 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 3 5 1 6 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1591]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1591_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1604 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1604]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
