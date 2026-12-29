module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData012

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_13_60_2263 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls2263]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls2263_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_360 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls360]) (d := 12)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_361 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 1 0 2 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls361]) (d := 12)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls361_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_363 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls363]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_790 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 2 1 0 6 4 5 3]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls790]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls790_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_1154 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 3 1 2 0 6 5 4]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls1154]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls1154_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_1172 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls1172]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls1172_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_1189 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls1189]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls1189_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_1198 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls1198]) (d := 8)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls1198_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_1521 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 4 1 2 6 0 5 3]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls1521]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls1521_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_1877 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 5 1 2 3 6 0 4]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls1877]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls1877_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_1916 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls1916]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_2237 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 6 1 2 3 5 4 0]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls2237]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls2237_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_62_2276 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 6 5 4, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls3, ls13, ls62, ls2276]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls62_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_63_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 4 3 5 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls63, ls372]) (d := 12)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls63_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_63_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 4 3 5 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls63, ls387]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls63_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_63_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 4 3 5 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls13, ls63, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls63_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_63_787 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 4 3 5 6, perm7 2 1 0 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls13, ls63, ls787]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls63_ok (lowCons ls787_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_63_1164 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 4 3 5 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls63, ls1164]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls63_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_63_1177 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 4 3 5 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls3, ls13, ls63, ls1177]) (d := 12)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls63_ok (lowCons ls1177_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
