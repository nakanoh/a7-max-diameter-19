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
public import A7.LData011
public import A7.LData015
public import A7.LData017
public import A7.LData018
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_76_1242 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 2 5 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1242]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1242_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1275 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 4 1 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1275]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1275_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1279 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 4 1 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1279]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1279_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1288 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 4 2 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1288]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1288_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1290 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 4 2 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1290]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1290_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1299]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1338 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1338]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1345]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1345_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1347 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 5 2 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1347]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1347_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1351 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 5 2 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1351]) (d := 7)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1351_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1362]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1531 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 1 3 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1531]) (d := 7)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1531_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1540 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 1 5 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1540]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1540_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1542 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1542]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1542_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1575 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1575]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1575_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 2 1 5 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1579]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1588 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 2 3 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1588]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1588_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1590 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 2 3 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1590]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1590_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1599 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 2 5 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1599]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1599_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 3 1 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1636]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1636_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
