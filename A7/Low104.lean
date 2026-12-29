module

public import A7.LData000
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData016
public import A7.LData018
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_148_1338 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1338]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1347 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 5 2 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1347]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1347_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1351 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 5 2 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1351]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1351_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1362]) (d := 7)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1531 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 4 1 3 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1531]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1531_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1540 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 4 1 5 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1540]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1540_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 4 2 1 5 3 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1579]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1588 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 4 2 3 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1588]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1588_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1590 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 4 2 3 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1590]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1590_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1599 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 4 2 5 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1599]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1599_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 4 3 1 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1636]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1708 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 4 5 2 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1708]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1708_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1888 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 5 1 3 2 4 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1888]) (d := 10)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1888_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1936]) (d := 10)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1951 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 5 2 3 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1951]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1951_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1960 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 5 2 4 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1960]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1960_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2023 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 5 3 4 2 1 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls2023]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2023_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2248 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2248]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2248_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 1 3 5 2 4 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2254]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2263 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2263]) (d := 10)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2263_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
