module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData020
public import A7.LData021
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_1346 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 3 5 2 0 6 4 1]) 16 :=
  lowBound (l := [ls3, ls12, ls1346]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1346_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_1348 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 3 5 2 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls1348]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1348_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_1355 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 3 5 2 6 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls1355]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1355_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_60_361 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 1 0 2 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls361]) (d := 13)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls361_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 1 0 2 3 6 5 4]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls362]) (d := 13)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls362_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls367]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls372]) (d := 12)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls387]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_782 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 2 1 0 3 6 5 4]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls782]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls782_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_790 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 2 1 0 6 4 5 3]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls790]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls790_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_1154 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 3 1 2 0 6 5 4]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls1154]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls1154_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_1182 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 3 1 5 4 0 6 2]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls1182]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls1182_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_1189 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls1189]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls1189_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls1194]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls1194_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls1554]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_1877 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 5 1 2 3 6 0 4]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls1877]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls1877_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_1883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls1883]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_2237 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 6 1 2 3 5 4 0]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls2237]) (d := 12)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls2237_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_2243 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls2243]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_60_2248 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 3 4 6 5, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls3, ls13, ls60, ls2248]) (d := 12)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok (lowCons ls2248_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
