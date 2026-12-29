module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_4_72_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 3 1 4 5 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls72, ls420]) (d := 11)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls72_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_72_492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 3 1 4 5 6, perm7 1 3 2 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls72, ls492]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls72_ok (lowCons ls492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_72_1527 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 3 1 4 5 6, perm7 4 1 3 2 0 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls72, ls1527]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls72_ok (lowCons ls1527_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_72_1575 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 3 1 4 5 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls72, ls1575]) (d := 10)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls72_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_72_2248 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 3 1 4 5 6, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls1, ls4, ls72, ls2248]) (d := 10)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls72_ok (lowCons ls2248_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_72_2296 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 3 1 4 5 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls1, ls4, ls72, ls2296]) (d := 11)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls72_ok (lowCons ls2296_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_87_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 4 3 1 5 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls87, ls400]) (d := 7)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_87_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 4 3 1 5 6, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls87, ls555]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok (lowCons ls555_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_87_616 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 4 3 1 5 6, perm7 1 5 2 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls4, ls87, ls616]) (d := 7)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok (lowCons ls616_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_87_1164 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 4 3 1 5 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls87, ls1164]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_87_1177 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 4 3 1 5 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls87, ls1177]) (d := 7)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok (lowCons ls1177_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_87_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 4 3 1 5 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls87, ls1212]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_87_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 4 3 1 5 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls87, ls1542]) (d := 7)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_87_1903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 4 3 1 5 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls4, ls87, ls1903]) (d := 7)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_87_1936 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 2 4 3 1 5 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls4, ls87, ls1936]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_387 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls387]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls400]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls840]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_1164 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls1164]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_1177 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls1177]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls1177_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
