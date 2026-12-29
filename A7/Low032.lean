module

public import A7.LData000
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData011
public import A7.LData013
public import A7.LData016
public import A7.LData020
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_63_1588 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 2 3 1 5 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1588]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1588_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1602 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 2 5 3 0 6 1]) 16 :=
  lowBound (l := [ls1, ls63, ls1602]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1602_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1603 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 2 5 3 1 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1603]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1603_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1604 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1604]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1660 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 3 5 1 2 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1660]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1660_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1737 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 5 6 3 0 2 1]) 16 :=
  lowBound (l := [ls1, ls63, ls1737]) (d := 12)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1737_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1738 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 5 6 3 1 0 2]) 16 :=
  lowBound (l := [ls1, ls63, ls1738]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1738_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1891 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 1 3 4 2 6 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1891]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1891_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1892 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 1 3 4 6 0 2]) 16 :=
  lowBound (l := [ls1, ls63, ls1892]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1892_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1894 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 1 3 6 2 0 4]) 16 :=
  lowBound (l := [ls1, ls63, ls1894]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1894_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1907 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 1 4 6 3 0 2]) 16 :=
  lowBound (l := [ls1, ls63, ls1907]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1919 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 1 6 4 3 2 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1919]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1919_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1948 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 2 3 1 4 6 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1948]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1948_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1949 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 2 3 1 6 0 4]) 16 :=
  lowBound (l := [ls1, ls63, ls1949]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1949_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1963 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 2 4 3 1 6 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1963]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1963_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 2 4 3 6 0 1]) 16 :=
  lowBound (l := [ls1, ls63, ls1964]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1976 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 2 6 3 4 1 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1976]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1976_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_2020 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 3 4 1 2 6 0]) 16 :=
  lowBound (l := [ls1, ls63, ls2020]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls2020_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_2021 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 3 4 1 6 0 2]) 16 :=
  lowBound (l := [ls1, ls63, ls2021]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls2021_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_2099 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 5 4 6 3 2 0 1]) 16 :=
  lowBound (l := [ls1, ls63, ls2099]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls2099_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
