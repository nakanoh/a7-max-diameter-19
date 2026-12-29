module

public import A7.LData000
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData012
public import A7.LData014
public import A7.LData018
public import A7.LData022
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_145_1222 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 2 1 6 4 0 5]) 16 :=
  lowBound (l := [ls3, ls145, ls1222]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1222_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1234 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 2 4 6 1 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1234]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1234_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 2 6 4 0 5 1]) 16 :=
  lowBound (l := [ls3, ls145, ls1254]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1277 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 4 1 2 6 0 5]) 16 :=
  lowBound (l := [ls3, ls145, ls1277]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1277_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1279 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 4 1 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls1279]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1279_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1291 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 4 2 5 1 6 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1291]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1291_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1340 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 5 1 4 6 0 2]) 16 :=
  lowBound (l := [ls3, ls145, ls1340]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1340_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1342 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 5 1 6 2 0 4]) 16 :=
  lowBound (l := [ls3, ls145, ls1342]) (d := 7)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1342_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1350 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 5 2 4 0 6 1]) 16 :=
  lowBound (l := [ls3, ls145, ls1350]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1350_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1354 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 5 2 6 1 4 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1354]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1354_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1397 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 6 1 2 5 0 4]) 16 :=
  lowBound (l := [ls3, ls145, ls1397]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1397_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1403 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 6 1 5 4 0 2]) 16 :=
  lowBound (l := [ls3, ls145, ls1403]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1403_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1413 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 6 2 5 0 4 1]) 16 :=
  lowBound (l := [ls3, ls145, ls1413]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1413_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1422 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 6 4 2 0 5 1]) 16 :=
  lowBound (l := [ls3, ls145, ls1422]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1422_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1532 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1532]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1541 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 5 2 6 3 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1541]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1541_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1542 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls3, ls145, ls1542]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1542_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1543 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 5 3 2 6 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1543]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1543_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1544 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 5 3 6 0 2]) 16 :=
  lowBound (l := [ls3, ls145, ls1544]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1544_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 6 2 5 0 3]) 16 :=
  lowBound (l := [ls3, ls145, ls1553]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1553_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
