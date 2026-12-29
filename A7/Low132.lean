module

public import A7.LData000
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData016
public import A7.LData017
public import A7.LData022
public import A7.LData023
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_505_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1362]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1397 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 6 1 2 5 0 4]) 16 :=
  lowBound (l := [ls3, ls505, ls1397]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1397_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1398 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 6 1 4 0 5 2]) 16 :=
  lowBound (l := [ls3, ls505, ls1398]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1398_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1402 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 6 1 5 2 4 0]) 16 :=
  lowBound (l := [ls3, ls505, ls1402]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1402_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1422 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 6 4 2 0 5 1]) 16 :=
  lowBound (l := [ls3, ls505, ls1422]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1422_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1590 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 4 2 3 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1590]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1590_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1616 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 4 2 6 3 5 0 1]) 16 :=
  lowBound (l := [ls3, ls505, ls1616]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1616_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 4 3 1 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1636]) (d := 11)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1737 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 4 5 6 3 0 2 1]) 16 :=
  lowBound (l := [ls3, ls505, ls1737]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1737_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1948 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 2 3 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls505, ls1948]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1948_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1951 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 2 3 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1951]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1951_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1960 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 2 4 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1960]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1960_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1963 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 2 4 3 1 6 0]) 16 :=
  lowBound (l := [ls3, ls505, ls1963]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1963_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1973 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 2 6 1 4 0 3]) 16 :=
  lowBound (l := [ls3, ls505, ls1973]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1973_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1996 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 3 1 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls505, ls1996]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1996_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_2023 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 3 4 2 1 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls2023]) (d := 11)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls2023_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_2059 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 4 1 3 2 6 0]) 16 :=
  lowBound (l := [ls3, ls505, ls2059]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls2059_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_2063 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 4 1 6 3 2 0]) 16 :=
  lowBound (l := [ls3, ls505, ls2063]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls2063_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_2122 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 6 1 4 2 3 0]) 16 :=
  lowBound (l := [ls3, ls505, ls2122]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls2122_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_2159 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 5 6 4 3 2 1 0]) 16 :=
  lowBound (l := [ls3, ls505, ls2159]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls2159_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
