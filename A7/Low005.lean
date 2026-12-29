module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData009

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_3_144_387 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 2 5 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls144, ls387]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls144_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_144_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 2 5 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls144, ls840]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls144_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_144_1164 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 2 5 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls144, ls1164]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls144_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_144_1177 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 2 5 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls144, ls1177]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls144_ok (lowCons ls1177_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_144_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 2 5 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls144, ls1542]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls144_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_144_1647 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 2 5 6, perm7 4 3 2 1 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls144, ls1647]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls144_ok (lowCons ls1647_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_144_1903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 2 5 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls144, ls1903]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls144_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_144_2008 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 2 5 6, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls144, ls2008]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls144_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls400]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_412 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls412]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls412_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls840]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_1177 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls1177]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1177_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_1189 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls1189]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1189_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls1542]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_1554 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls1554]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_1903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls1903]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_1916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls1916]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_2008 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls2008]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_2276 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls2276]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_157_2368 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls1, ls3, ls157, ls2368]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls157_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
