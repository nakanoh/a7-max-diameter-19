module

public import A7.LData000
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData011
public import A7.LData013
public import A7.LData014
public import A7.LData016
public import A7.LData020
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_90_1249 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 2 6 0 4 1 5]) 16 :=
  lowBound (l := [ls1, ls90, ls1249]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1249_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1370 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls1, ls90, ls1370]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1559 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 1 6 5 3 0 2]) 16 :=
  lowBound (l := [ls1, ls90, ls1559]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1578 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 2 1 5 0 6 3]) 16 :=
  lowBound (l := [ls1, ls90, ls1578]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1578_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1588 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 2 3 1 5 0 6]) 16 :=
  lowBound (l := [ls1, ls90, ls1588]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1588_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1589 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls1, ls90, ls1589]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1604 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls1, ls90, ls1604]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1614 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 2 6 3 0 1 5]) 16 :=
  lowBound (l := [ls1, ls90, ls1614]) (d := 9)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1614_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1616 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 2 6 3 5 0 1]) 16 :=
  lowBound (l := [ls1, ls90, ls1616]) (d := 9)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1616_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1660 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 3 5 1 2 0 6]) 16 :=
  lowBound (l := [ls1, ls90, ls1660]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1660_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1737 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 5 6 3 0 2 1]) 16 :=
  lowBound (l := [ls1, ls90, ls1737]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1737_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1738 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 4 5 6 3 1 0 2]) 16 :=
  lowBound (l := [ls1, ls90, ls1738]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1738_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1892 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 1 3 4 6 0 2]) 16 :=
  lowBound (l := [ls1, ls90, ls1892]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1892_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1906 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 1 4 6 2 3 0]) 16 :=
  lowBound (l := [ls1, ls90, ls1906]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1906_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1907 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 1 4 6 3 0 2]) 16 :=
  lowBound (l := [ls1, ls90, ls1907]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1943 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 2 1 6 4 3 0]) 16 :=
  lowBound (l := [ls1, ls90, ls1943]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1943_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1963 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 2 4 3 1 6 0]) 16 :=
  lowBound (l := [ls1, ls90, ls1963]) (d := 10)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1963_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1996 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 3 1 2 4 6 0]) 16 :=
  lowBound (l := [ls1, ls90, ls1996]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1996_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_2012 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 3 2 4 6 0 1]) 16 :=
  lowBound (l := [ls1, ls90, ls2012]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls2012_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_2014 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 3 2 6 1 0 4]) 16 :=
  lowBound (l := [ls1, ls90, ls2014]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls2014_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
