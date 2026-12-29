module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData024

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_3_643 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 5 4 3 2 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls643]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls643_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_644 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls1, ls3, ls644]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_656 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 5 6 3 4 2 0]) 16 :=
  lowBound (l := [ls1, ls3, ls656]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls656_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_1296 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 3 4 5 0 1 6 2]) 16 :=
  lowBound (l := [ls1, ls3, ls1296]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls1296_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_1370 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls1, ls3, ls1370]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_1737 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 4 5 6 3 0 2 1]) 16 :=
  lowBound (l := [ls1, ls3, ls1737]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls1737_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_4_28_196_1516 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 1 4 3 5 2 6, perm7 0 4 2 3 5 1 6, perm7 4 1 2 3 5 0 6]) 16 :=
  lowBound (l := [ls1, ls4, ls28, ls196, ls1516]) (d := 7)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls28_ok (lowCons ls196_ok (lowCons ls1516_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_4_28_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 1 4 3 5 2 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls28, ls420]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls28_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_28_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 1 4 3 5 2 6, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls28, ls555]) (d := 7)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls28_ok (lowCons ls555_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_28_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 1 4 3 5 2 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls28, ls840]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls28_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_28_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 1 4 3 5 2 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls28, ls903]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls28_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_28_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 1 4 3 5 2 6, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls4, ls28, ls1710]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls28_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_61_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 1 3 5 4 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls61, ls372]) (d := 12)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_61_387 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 1 3 5 4 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls61, ls387]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_61_492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 1 3 5 4 6, perm7 1 3 2 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls61, ls492]) (d := 11)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_61_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 1 3 5 4 6, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls61, ls555]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls555_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_61_1164 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 1 3 5 4 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls61, ls1164]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_61_1189 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 1 3 5 4 6, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls1, ls4, ls61, ls1189]) (d := 11)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls1189_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_61_1527 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 1 3 5 4 6, perm7 4 1 3 2 0 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls61, ls1527]) (d := 10)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls1527_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_61_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 1 3 5 4 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls61, ls1542]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
