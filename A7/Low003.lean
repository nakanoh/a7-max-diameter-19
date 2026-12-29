module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_3_60_1903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls1903]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_1916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls1916]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_61_1164 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls61, ls1164]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_61_1177 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls61, ls1177]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1177_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_61_1527 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 3 2 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls61, ls1527]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1527_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_61_1554 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls61, ls1554]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_61_1888 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 5 1 3 2 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls61, ls1888]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1888_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_61_1916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls1, ls3, ls61, ls1916]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_61_2263 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls1, ls3, ls61, ls2263]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls61_ok (lowCons ls2263_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_61_2276 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls1, ls3, ls61, ls2276]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls61_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_72_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 4 5 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls72, ls372]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls72_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_72_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 4 5 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls72, ls420]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls72_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_72_492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 4 5 6, perm7 1 3 2 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls72, ls492]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls72_ok (lowCons ls492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_72_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 4 5 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls72, ls1212]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls72_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_72_1527 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 4 5 6, perm7 4 1 3 2 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls72, ls1527]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls72_ok (lowCons ls1527_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_72_1575 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 4 5 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls72, ls1575]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls72_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_72_1888 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 4 5 6, perm7 5 1 3 2 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls72, ls1888]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls72_ok (lowCons ls1888_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_72_1936 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 4 5 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls72, ls1936]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls72_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_87_387 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 4 3 1 5 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls87, ls387]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls87_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_87_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 4 3 1 5 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls87, ls420]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls87_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
