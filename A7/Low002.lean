module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_3_40_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls555]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls555_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_616 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 1 5 2 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls616]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls616_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls840]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls903]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls964]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_1284 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 3 4 2 0 1 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls1284]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls1284_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_1345 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls1345]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls1710]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls2132]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls372]) (d := 14)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_387 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls387]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls400]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 3 2 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls492]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls555]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls555_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_616 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 2 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls616]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls616_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_1164 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls1164]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_1177 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls1177]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1177_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_1527 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 4 1 3 2 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls1527]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1527_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls1542]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_60_1888 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 3 2 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls60, ls1888]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1888_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
